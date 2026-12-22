// A reader for the commercial geometry and table evidence. No solver headers.
#pragma once
#include <algorithm>
#include <array>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
#include <numeric>
#include <cstdarg>
#include <utility>
namespace independent {
using namespace std;
using U=uint64_t;
constexpr int N=160, P=960, S=480, W=15;
static int stage_depth, decision_x[N+1], decision_p[N+1];
[[noreturn]] static void fail(const char *reason,...) {
    fprintf(stderr,"REPLAY REFUSED depth %d",stage_depth);
    for(int i=1;i<=stage_depth;i++)fprintf(stderr," %d/%d",decision_x[i],decision_p[i]);
    fprintf(stderr,"\n");
    va_list args; va_start(args,reason);vfprintf(stderr,reason,args);va_end(args);
    fprintf(stderr,"\n");
    exit(86);
}
#define ENSURE(e) do {if(!(e)) fail("%s:%d %s",__FILE__,__LINE__,#e);} while(0)
inline int low(U b){return __builtin_ctzll(b);}
inline int pop(U b){return __builtin_popcountll(b);}
inline U bit(int i){return U(1)<<i;}
struct Set {
    U w[W];
    inline void clear(){memset(w,0,sizeof w);}
    inline bool has(int p)const{return w[p/64]&bit(p%64);}
    inline void add(int p){w[p/64]|=bit(p%64);}
    inline void del(int p){w[p/64]&=~bit(p%64);}
    inline int first()const{for(int i=0;i<W;i++)if(w[i])return 64*i+low(w[i]);return -1;}
    inline int size()const{int n=0;for(U z:w)n+=pop(z);return n;}
    inline bool any()const{U b=0;for(U z:w)b|=z;return b!=0;}
    inline bool meets(const Set& o)const{U b=0;for(int i=0;i<W;i++)b|=w[i]&o.w[i];return b!=0;}
    inline void absorb(const Set &o){for(int i=0;i<W;i++)w[i]|=o.w[i];}
    inline void retain(const Set &o){for(int i=0;i<W;i++)w[i]&=o.w[i];}
    inline bool operator==(const Set &o)const{return !memcmp(w,o.w,sizeof w);}
    template<class F> inline void each(F f)const {
        for(int i=0;i<W;i++)for(U b=w[i];b;b&=b-1)f(i*64+low(b));
    }
};
static_assert(sizeof(Set)==W*sizeof(U));
struct Board {
    Set domain[N];
    int fixed[N];
};
struct Link {int y,side;};
struct Vertex {
    int n,cell[6],in[6];
};
static Link edge[N][3];
static Vertex vertex[N][3]; // start with incoming side, advance clockwise
static int hand[N], frame[N][3];
static int physical[P][3], local[P][3], orient[2][3][S];
static int mark[S], opposed[S], degree[S], rank_of[S][S];
static unsigned char ink_count[S], slot[S][6];
static bool compatible[S][S];
static int8_t ink[S][11];
static Set occupancy[3][S],allow[3][S],freePose[2];
static vector<int> partners[S];
static int next_side(int e){return e-e%3+(e+1)%3;}
static void surface(){
    // Each face is an order-four subdivision. An odd column is embedded
    // in the other orientation within the row. The lower chart faces us.
    for(int x=0;x<N;x++) {
        int f=x/16, w=7,c=x%16;
        while(c>=w){c-=w;w-=2;}
        hand[x]=(int(f>=5)+(c%2))%2;
        int stem=(c%2)?x+w-1: w==7?(x+80)%N:x-w-1;
        edge[x][0]={stem,0};
        edge[x][1]={c?x-1:x+w-1+(f%5?-16:64),2};
        edge[x][2]={c+1<w?x+1:x-w+1+(f%5==4?-64:16),1};
    }
    int count[7]={};
    for(int x=0;x<N;x++)for(int s=0;s<3;s++){
        Link b=edge[x][s];
        ENSURE(0<=b.y && b.y<N && b.y!=x && edge[b.y][b.side].y==x && edge[b.y][b.side].side==s);
        for(int j=0;j<s;j++)ENSURE(edge[x][j].y!=b.y);
        auto &v=vertex[x][s];
        int y=x,side=s;
        do{
            ENSURE(v.n<6);
            for(int j=0;j<v.n;j++)ENSURE(v.cell[j]!=y);
            v.cell[v.n]=y;v.in[v.n++]=side;
            Link d=edge[y][(side+(hand[y]?2:1))%3];
            y=d.y;side=d.side;
        }while(y!=x);
        ENSURE(side==s && v.n>=4);
        count[v.n]++;
    }
    ENSURE(count[4]==20&&count[5]==10&&count[6]==450);
    for(int p=0;p<P;p++){
        int h=p%2;
        freePose[h].add(p);
        for(int s=0;s<3;s++){
            int a=(p/2+(h?2-s:s))%3,e=3*(p/6)+a;
            physical[p][s]=e; local[p][a]=s; orient[h][s][e]=p;
        }
    }
    // Rotate back to face zero. The row is read backwards if the rotation
    // exchanges poles. The base remains the base, and left and right trade.
    int freq[48]={};
    for(int x=0;x<N;x++){
        int col=x%16,w=7;
        while(col>=w){col-=w;w-=2;}
        int y=x<80?x%16:x%16+w-1-2*col;
        for(int o=hand[x];o<6;o+=2){
            int q=hand[y];
            while(q<6&&physical[q][0]!=physical[o][0])q+=2;
            ENSURE(q<6 && physical[q][1]==physical[o][x<80?1:2] && physical[q][2]==physical[o][x<80?2:1]);
            frame[x][o/2]=3*y+q/2;
            freq[frame[x][o/2]]++;
        }
    }
    for(int k:freq)ENSURE(k==10);
}
struct Components {
    // A vertex here is one printed segment, identified by seat and digit.
    // Only added joins are undone. Paths are never compressed into links
    // on the unfilled part of the board.
    int parent[3*N],trail[3*N],n;
    void init(){iota(parent,parent+3*N,0);n=0;}
    int root(int a)const{while(parent[a]!=a)a=parent[a];return a;}
    void reset(int z){while(n>z){int a=trail[--n];parent[a]=a;}}
    bool join(int a,int b){
        a=root(a);b=root(b); if(a==b)return false;
        parent[a]=b;trail[n++]=a;return true;
    }
    bool seam(int x,int a,int y,int b){
        for(int j=0;j<ink_count[a];j++){
            int k=slot[a][j];
            if(!join(3*x+ink[a][k],3*y+ink[b][10-k]))return false;
        }
        return true;
    }
};
static void read_catalogue(const char *path){
    ifstream in(path);int idx,total=0;
    for(int t=0;t<N;t++){
        string line;ENSURE(in>>idx>>line);
        ENSURE(idx==t+1&&line.size()==33);
        int repeat[4]={};
        for(int j=0;j<33;j++){
            int e=3*t+j/11,k=j%11,z=line[j]-'0';
            ENSURE(0<=z&&z<=3);
            repeat[z]++;
            ink[e][k]=z-1;
            if(!z)continue;
            ENSURE(ink_count[e]<6);slot[e][ink_count[e]++]=k;
            mark[e]|=1<<k;opposed[e]|=1<<(10-k);total++;
        }
        ENSURE(repeat[0]<33);
        for(int d=1;d<=3;d++)ENSURE(repeat[d]==0||repeat[d]==2);
    }
    string tail;
    ENSURE(!(in>>tail)&&total==730);
    Components pair;pair.init();
    for(int a=0;a<S;a++)for(int b=0;b<S;b++)if(mark[a]==opposed[b]){
        for(int h=0;h<2;h++)for(int j=0;j<3;j++)occupancy[j][a].add(orient[h][j][b]);
        compatible[a][b]=a/3!=b/3 && pair.seam(0,a,1,b);
        pair.reset(0);
    }
    // Every forced contact spends its two sides. No other side on the
    // first piece may then be matched to a side on the second piece.
    bool altered=true;
    while(altered){
        altered=false;
        for(int a=0;a<S;a++){
            int n=0,b=-1;
            for(int i=0;i<S;i++)if(compatible[a][i]){n++;b=i;}
            ENSURE(n>0);
            if(n!=1)continue;
            auto ban=[&](int i,int j){
                if(compatible[i][j]){compatible[i][j]=compatible[j][i]=false;altered=true;}
            };
            for(int i=0;i<S;i++)if(i!=a)ban(i,b);
            for(int i=a-a%3;i<a-a%3+3;i++)for(int j=b-b%3;j<b-b%3+3;j++)if(i!=a||j!=b)ban(i,j);
        }
    }
    int sum=0;
    for(int a=0;a<S;a++)for(int b=0;b<S;b++){
        rank_of[a][b]=-1;
        if(!compatible[a][b])continue;
        ENSURE(compatible[b][a]);sum++;
        for(int h=0;h<2;h++)for(int j=0;j<3;j++)allow[j][a].add(orient[h][j][b]);
        partners[a].push_back(b);rank_of[a][b]=degree[a]++;
    }
    ENSURE(sum==6070);
}
struct ArcList { int first,length; };
static vector<U> stars[N];
static vector<ArcList> arc[3][S];
static vector<array<unsigned short,3>> codes;
static int staridx(int t,int a,int b,int c){
    return ((a+1)*(1+degree[3*t+1])+b+1)*(degree[3*t+2]+1)+c+1;
}
static void tables(const char *path) {
    // The six-layer exclusion audit and ring recovery apply to this
    // byte stream. Reconstruct all wildcards by directly forgetting
    // coordinates. Do not use a stride or index from the worker.
    ifstream file(path, ios::binary);
    ENSURE(file);file.seekg(384);
    auto get=[&](){int x=file.get();ENSURE(x>=0);return x;};
    auto word=[&](){int a=get();return a+256*get();};
    for(int v:degree)ENSURE(v==get());
    for(auto &r:partners)for(int v:r)ENSURE(v==word());
    int triples=0;
    for(int t=0;t<N;t++){
        int A=degree[3*t],B=degree[3*t+1],C=degree[3*t+2];
        auto &v=stars[t];v.resize((1+A)*(1+B)*(1+C));
        for(int a=0;a<A;a++)for(int b=0;b<B;b++)for(int c=0;c<C;c++){
            U mask=0;
            for(int k=0;k<6;k++)mask|=U(get())<<(8*k);
            for(int keep=0;keep<8;keep++)v[staridx(t,keep&1?a:-1,keep&2?b:-1,keep&4?c:-1)]|=mask;
            triples++;
        }
    }
    ENSURE(triples==243623);
    int lists=0,skips=0;
    for(int n=0;n<3;n++)for(int e=0;e<S;e++) {
        for(int i=0;i<degree[e]*degree[next_side(e)];i++){
            int len=get();ENSURE(len<=33);
            lists++;arc[n][e].push_back({int(codes.size()),len});
            if(len==33){skips++;continue;}
            for(int u=0;u<len;u++){
                array<unsigned short,3> code={};
                for(int j=0;j<=n;j++){
                    int w=word(); ENSURE(w<S);code[j]=w;
                }
                codes.push_back(code);
            }
        }
    }
    ENSURE(file.peek()==EOF && codes.size()==719074 && lists==204087 && skips==18778);
}
static bool star(int x,int p,const int *fixed){
    int m[3];
    for(int s=0;s<3;s++){
        Link b=edge[x][s];
        int l=fixed[b.y],a=physical[p][s];
        int r=l<0?-1:rank_of[a][physical[l][b.side]];
        if(l>=0 && r<0)return false;
        m[a%3]=r;
    }
    return stars[p/6][staridx(p/6,m[0],m[1],m[2])]&bit(frame[x][p%6/2]);
}
} // namespace independent
