// Untrusted producer. The checker reads only seat and corner questions
// and closed-loop witnesses. It reconstructs all required alternatives.
// Generation limits, costs and negative search results cannot prove a claim.
#include "physical.hpp"
#include <iostream>
using namespace independent;
using Tape = vector<unsigned char>;

// Only the untrusted proposer uses distances. They describe the physical
// seat graph with unit edge weights, independent of occupancy and printing.
static int dist[N][N];

static void distances(){
    for(int x=0;x<N;x++){
        int queue[N],n=1;
        queue[0]=x;
        fill(dist[x],dist[x]+N,N);
        dist[x][x]=0;
        for(int i=0;i<n;i++){
            for(const auto &e:edge[queue[i]])if(dist[x][e.y]==N){
                dist[x][e.y]=dist[x][queue[i]]+1;
                queue[n++]=e.y;
            }
        }
        ENSURE(n==N);
    }
}

// At most 45 mates per commercial edge. Each bit refers to a physical
// mate in trial order. orderOf translates to the original catalogue rank.
// The same permutation must be used for stock, contacts and permissions.
static U follows[S][S],precedes[S][S];
static U oneEdge[N][3][S];
static vector<array<U,48>> permits[S];

struct Way {Link s,t;};
static Way legs[N][3];
static int cycle[S][2];
static int orderOf[S][64];
static void fold(){
    int fixed[N];
    fill(fixed,fixed+N,-1);
    for(int x=0;x<N;x++)for(int j=0;j<3;j++){
        legs[x][j]={edge[x][(j+(hand[x]?2:1))%3],edge[x][(j+(hand[x]?1:2))%3]};
    }
    for(int a=0;a<S;a++){cycle[a][0]=next_side(a);cycle[a][1]=next_side(next_side(a));}
    U across[S][48]={};
    bool touched[S][48]={};
    for(int y=0;y<N;y++)for(int j=0;j<3;j++)for(int a=0;a<S;a++){
        auto [x,i]=edge[y][j];
        int q=orient[hand[x]][i][a],f=frame[x][q%6/2];
        U mask=oneEdge[y][j][a];
        if(touched[a][f])ENSURE(mask==across[a][f]);
        else{
            // Verify every bit of the first mask in a frame against
            // the original physical test with only this contact set.
            fixed[x]=q;
            for(int k=0;k<degree[a];k++){
                int b=partners[a][orderOf[a][k]];
                int p=orient[hand[y]][j][b];
                ENSURE(bool(mask&bit(k))==star(y,p,fixed));
            }
            fixed[x]=-1;
        }
        touched[a][f]=true;across[a][f]=mask;
    }

    for(int a=0;a<S;a++)for(auto &z:permits[a])for(int f=0;f<48;f++){
        ENSURE(touched[a][f]);
        z[f]&=across[a][f];
    }
}
// A trial that looks hard to refute can disqualify a proposed proof
// quickly. Store mate ranks in a convenient trial order. The immutable
// catalogue, star indices and corner paths all retain their original ranks.
static U rankBit[S][S];
static void rankOrder(){
    for(int a=0;a<S;a++){
        ENSURE(degree[a]>0 && degree[a]<=64);
        long long score[64];
        for(int k=0;k<degree[a];k++){
            orderOf[a][k]=k;
            int b=partners[a][k];
            int c=next_side(b),d=next_side(c);
            score[k]=degree[c]*degree[d];
        }
        stable_sort(orderOf[a],orderOf[a]+degree[a],
            [&](int i,int j){return score[i]>score[j];});
        for(int k=0;k<degree[a];k++){
            int b=partners[a][orderOf[a][k]];
            ENSURE(rank_of[a][b]==orderOf[a][k] && !rankBit[a][b]);
            rankBit[a][b]=bit(k);
        }
    }
}
static int indexOf[S],groups=0;
struct Toggle {int g;U word;};
static vector<Toggle> delta[N];
// Two sides may use one stock mask precisely when their lists of
// physical owners agree, including repetitions and trial order.
static void inventory(){
    vector<vector<int>> keys;
    for(int a=0;a<S;a++){
        vector<int> key;
        for(int k=0;k<degree[a];k++)key.push_back(partners[a][orderOf[a][k]]/3);
        int id=int(find(keys.begin(),keys.end(),key)-keys.begin());
        if(id==groups){
            groups++;keys.push_back(key);
            U mask[N]={};
            for(int k=0;k<(int)key.size();k++)mask[key[k]]|=bit(k);
            for(int p=0;p<N;p++)if(mask[p])delta[p].push_back({id,mask[p]});
        }
        indexOf[a]=id;
    }
}
static void init_algebra(){
    rankOrder();
    inventory();
    for(int a=0;a<S;a++){
        ENSURE(degree[a]>0 && degree[a]<=64);
        for(int k=0;k<degree[a];k++){
            int b=partners[a][orderOf[a][k]];
            for(int c:partners[next_side(b)])follows[a][c]|=bit(k);
            for(int c:partners[next_side(next_side(b))])precedes[a][c]|=bit(k);
            int u[3]={-1,-1,-1};
            u[b%3]=rank_of[b][a];
            U m=stars[b/3][staridx(b/3,u[0],u[1],u[2])];
            for(int x=0;x<N;x++)for(int s=0;s<3;s++){
                int p=orient[hand[x]][s][b];
                if(m&bit(frame[x][p%6/2]))oneEdge[x][s][a]|=bit(k);
            }
        }
        int b=next_side(a),c=next_side(b);
        permits[a].resize((degree[b]+1)*(degree[c]+1));
        for(int i=-1;i<degree[b];i++)for(int j=-1;j<degree[c];j++){
            auto &z=permits[a][(i+1)*(degree[c]+1)+j+1];
            for(int k=0;k<degree[a];k++){
                int u[3];u[a%3]=k;u[b%3]=i;u[c%3]=j;
                U m=stars[a/3][staridx(a/3,u[0],u[1],u[2])];
                while(m){z[low(m)]|=rankBit[a][partners[a][k]];m&=m-1;}
            }
        }
    }
}
// The fan table already fixes both incident matches at each of its seats.
// Factor their contribution to the star index out of every later query.
struct StarRoute {U key;Link dest[6];};
static StarRoute starroute[N][3];
struct Stub {U plain;unsigned word;unsigned short base[5];unsigned char pieces[3];};
static vector<Stub> stubs;
// Interior three-seat support uses the low 48 bits of plain. The
// possible left ranks at seats 2 and 3 occupy bits 48..53 and first3.
// The right rank at seat 4 occupies bits 54..59. The rank at seat 3
// uses bits 27..31 of word and bit 60 of plain. The three physical
// codes occupy bits 0..26 of word. Each rank is less than 64.
struct Gap {U plain;unsigned word;unsigned char pieces[3];unsigned char first3;};
static_assert(sizeof(Gap)==16);
static vector<Gap> gaps;
static int advance_star[S][S];
static bool returns[S]={};
// A corner menu requires its centre and two distinct occupied neighbours.
// A seat menu requires an empty seat with at least one occupied neighbour.
static constexpr int limbs=(N+63)/64;
static U adjacent[N][limbs];
static constexpr int words=(3*N+63)/64;
// Bit 3*x+j represents the corner anchored at x on incoming side j.
// Planes 0..2 encode its three required occupied seats. Planes 3..5
// encode all the remaining seats. Repeat the last one for small rings,
// where testing that all remaining seats are occupied has the same result.
struct FrameBits {U mark[6][words]={};};
static FrameBits groupsFor[N];
static void init_front(){
    for(int x=0;x<N;x++)for(int j=0;j<3;j++){
        const auto &v=vertex[x][j];
        int id=3*x+j;
        auto set=[&](int k,int who){
            groupsFor[who].mark[k][id/64]|=bit(id%64);
        };
        ENSURE(v.cell[0]==x && 4<=v.n && v.n<=6);
        set(0,x);set(1,v.cell[1]);set(2,v.cell[v.n-1]);
        for(int k=2;k<5;k++)set(k+1,v.cell[min(k,v.n-2)]);
    }
    for(int x=0;x<N;x++){
        for(auto [y,j]:edge[x]){
            ENSURE(y>=0 && y<N && edge[y][j].y==x && y!=x);
            ENSURE(!(adjacent[x][y/64]&bit(y%64)));
            adjacent[x][y/64]|=bit(y%64);
        }
        for(const auto &v:vertex[x]){
            int left=v.cell[1],right=v.cell[v.n-1];
            ENSURE(left!=right && (adjacent[x][left/64]&bit(left%64))
                                && (adjacent[x][right/64]&bit(right%64)));
        }
    }
}
static U nearLast[N][limbs];
struct Frontier {
    U taken[limbs]={},one[limbs]={};
    FrameBits sides;
    U unlisted[words]={};
    void add(int x){
        taken[x/64]|=bit(x%64);
        for(int k=0;k<6;k++)for(int i=0;i<words;i++)
            sides.mark[k][i]|=groupsFor[x].mark[k][i];
        for(int i=0;i<limbs;i++){
            U m=adjacent[x][i];
            one[i]|=m;
        }
    }
};
// For a fixed hand and incoming side, each partner rank always maps to
// the same pose. Only skip sorting when the complete list is ordered.
struct Ranks {
    bool ordered;
    struct {unsigned short pose,piece;} item[64];
};
static Ranks ranks[2][3][S];
static void init_ranks(){
    for(int h=0;h<2;h++)for(int j=0;j<3;j++)for(int a=0;a<S;a++){
        auto &r=ranks[h][j][a];
        r.ordered=true;
        int prior=-1;
        for(int k=0;k<degree[a];k++){
            int p=orient[h][j][partners[a][orderOf[a][k]]];
            if(physical[p][0]<=prior)r.ordered=false;
            prior=physical[p][0];
            r.item[k]={static_cast<unsigned short>(p),static_cast<unsigned short>(p/6)};
        }
    }
}
// Holding two ranks fixed, allowing an occupied third contact cannot rescue
// a frame that has no support with that side free. Validate the implication
// over the installed catalogue, including all oriented ranks on the free side.
static void check_open_side(){
    for(int a=0;a<S;a++){
        int t=a/3,b=next_side(a),c=next_side(b);
        for(int z=0;z<S;z++){
            int k=rank_of[a][z];
            if(k>=0)ENSURE(k<degree[a] && partners[a][k]==z);
        }
        for(int i=0;i<degree[b];i++)for(int j=0;j<degree[c];j++){
            int m[3]={-1,-1,-1};
            m[b%3]=i;m[c%3]=j;
            int base=staridx(t,m[0],m[1],m[2]);
            U allowed=stars[t][base];
            ENSURE(!(allowed&~stars[t][advance_star[b][partners[b][i]]]));
            ENSURE(!(allowed&~stars[t][advance_star[c][partners[c][j]]]));
            for(int z:partners[a]){
                int idx=base+advance_star[a][z];
                ENSURE(idx>=0 && idx<int(stars[t].size()));
                ENSURE((stars[t][idx]&~allowed)==0);
            }
        }
    }
}
static void init_rings(){
    init_ranks();
    init_front();
    for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(dist[x][y]<=3)
        nearLast[x][y/64]|=bit(y%64);
    for(int e=0;e<S;++e)for(int i=1;i<ink_count[e];i++)for(int j=0;j<i;j++)
        if(ink[e][slot[e][i]]==ink[e][slot[e][j]])returns[e]=true;
    for(int a=0;a<S;a++)for(int b=0;b<S;b++){
        int t=a/3,m[3]={-1,-1,-1};
        m[a%3]=rank_of[a][b];
        advance_star[a][b]=(m[a%3]<0?-1:staridx(t,m[0],m[1],m[2]));
    }
    check_open_side();
    for(int x=0;x<N;x++)for(auto &v:vertex[x]){
        bool inside[N]={};
        for(int k=0;k<v.n;k++)inside[v.cell[k]]=true;
        for(int k=0;k<v.n;k++){
            int y=v.cell[k],j=(v.in[k]+(hand[y]?1:2))%3;
            int z=edge[y][j].y;
            ENSURE(!inside[z]);inside[z]=true;
        }
    }
    // Each representative centre/side determines the frame of every seat
    // along the corner, for each possible incoming side. Check all literal
    // locations, including rotations that exchange the two poles.
    static U gather[6][3][6][256]={};
    bool encountered[48]={};
    int eq[48][6][3]={};
    for(int x=0;x<N;x++)for(int j=0;j<3;j++){
        const auto &v=vertex[x][j];
        if(v.n!=6)continue;
        int c=frame[x][orient[hand[x]][j][0]/2];
        auto &route=starroute[x][j];route.key=bit(c);
        for(int k=1;k<6;k++){
            int y=v.cell[k],s=v.in[k];
            route.dest[k]=edge[y][(s+(hand[y]?1:2))%3];
            for(int l=0;l<3;l++){
                int f=frame[y][orient[hand[y]][s][l]/2];
                if(encountered[c])ENSURE(eq[c][k][l]==f);
                else {
                    eq[c][k][l]=f;
                    for(int q=0;q<256;q++)if(q&(1<<(f%8)))gather[k][l][f/8][q]|=bit(c);
                }
            }
        }
        encountered[c]=true;
    }
    stubs.resize(codes.size());gaps.resize(codes.size());
    for(int n=4;n<=6;n++)for(int e=0;e<S;e++){
        int f=next_side(e);
        for(int a=0;a<degree[e];a++)for(int b=0;b<degree[f];b++){
            auto l=arc[n-4][e][a*degree[f]+b];if(l.length==33)continue;
            for(int i=l.first;i<l.first+l.length;i++){
                int in[7];in[0]=e;in[1]=partners[f][b];in[n]=e;
                in[n-1]=next_side(next_side(partners[e][a]));
                for(int k=2;k<n-1;k++)in[k]=codes[i][k-2];
                stubs[i].plain=~U(0);gaps[i].plain=(U(1)<<48)-1;
                for(int k=1;k<n;k++){
                    int u=advance_star[in[k]][next_side(in[k-1])];
                    int v=advance_star[next_side(in[k])][in[k+1]];
                    ENSURE(u>=0 && v>=0);
                    ENSURE(u+v<65536);
                    stubs[i].base[k-1]=u+v;
                    if(n==6){
                        U m=stars[in[k]/3][u+v],supported=0;
                        for(int g=0;g<6;g++)supported|=gather[k][in[k]%3][g][(m>>(8*g))&255];
                        // For gaps 2,3,6,7 each of seats 2..4 is either
                        // missing or a fixed end that will be tested with all
                        // its occupied contacts. A third occupied contact
                        // cannot restore a missing two-contact support.
                        if(k>=2 && k<=4){
                            ENSURE(!(m&~stars[in[k]/3][u]));
                            ENSURE(!(m&~stars[in[k]/3][v]));
                            U left=rankBit[next_side(in[k-1])][in[k]];
                            U right=rankBit[in[k+1]][next_side(in[k])];
                            ENSURE(left && right);
                            auto &g=gaps[i];
                            g.plain&=supported|(~U(0)<<48);
                            g.word|=unsigned(in[k])<<((k-2)*9);
                            g.pieces[k-2]=in[k]/3;
                            if(k==2)g.plain|=U(low(left))<<48;
                            if(k==3){
                                g.first3=low(left);
                                g.word|=(unsigned(low(right))&31u)<<27;
                                g.plain|=U(low(right)>>5)<<60;
                            }
                            if(k==4)g.plain|=U(low(right))<<54;
                        }
                        stubs[i].plain&=supported;
                    }
                    if(k>1 && k<n-1){
                        for(int j=2;j<k;j++)ENSURE(in[k]/3!=in[j]/3);
                        stubs[i].word|=unsigned(in[k])<<((k-2)*9);
                        stubs[i].pieces[k-2]=in[k]/3;
                    }
                }
            }
        }
    }
}

static constexpr int lift_limit=128;
// All rows for a particular corner put tiles on exactly the same seats.
// Build the ordered tests from occupancy alone. Unknown external seats
// must be treated as possible, never as empty.
struct Neighbours {
    struct Probe { unsigned char x,j; };
    unsigned char count=0, n=0, seats[3];
    Probe fans[27];
};
static Neighbours nearRing[N][3][8][32];
static void precompute_neighbours(){
    for(int centre=0;centre<N;centre++)for(int side=0;side<3;side++){
        const auto &v=vertex[centre][side];
        if(v.n!=6)continue;
        ENSURE(v.cell[0]==centre && v.in[0]==side);
        for(int holes=1;holes<8;holes++){
            int fill=holes<<2, relevant=fill|(fill>>1)|(fill<<1);
            for(int t=0;t<32;t++){
                int contact=t<<1;
                if(contact & ~relevant)continue;
                auto &dest=nearRing[centre][side][holes][t];
                int occupied[N]={}; // zero unknown, positive filled, negative empty
                for(int k=0;k<v.n;k++)occupied[v.cell[k]]=1;
                for(int k=1;k<v.n;k++)if(relevant&(1<<k)){
                    auto w=starroute[centre][side].dest[k].y;
                    ENSURE(!occupied[w]);
                    occupied[w]=contact&(1<<k)?1:-1;
                }
                auto offer=[&](int x,int j){
                    const auto &u=vertex[x][j];
                    ENSURE(occupied[x]>0);
                    if(occupied[u.cell[1]]<0 || occupied[u.cell[u.n-1]]<0)return;
                    bool need=false;
                    for(int k=2;k<u.n-1;k++)if(occupied[u.cell[k]]<=0)need=true;
                    if(!need)return;
                    for(int i=0;i<dest.n;i++)if(dest.fans[i].x==x && dest.fans[i].j==j)return;
                    ENSURE(dest.n<27);
                    dest.fans[dest.n++]={(unsigned char)x,(unsigned char)j};
                };
                for(int k=2;k<=4;k++)if(fill&(1<<k)){
                    int x=v.cell[k];
                    for(auto [y,j]:edge[x]){
                        ENSURE(occupied[y]!=0);
                        if(occupied[y]<0){
                            ENSURE(dest.count<3);
                            dest.seats[dest.count++]=y;
                        }else{
                            offer(y,j);
                            offer(y,(j+(hand[y]?1:2))%3);
                        }
                    }
                    for(int j=0;j<3;j++)offer(x,j);
                }
            }
        }
    }
}

struct Search {
    int board[N], count = 0, split = -1, budget = 0, work = 0;
    bool used[N] = {}, issued[P] = {};
    Components lines;
    Tape tape;
    // blocked contains permanent placements at this recursion level.
    // Do not infer that every other piece is free. The used array also
    // includes all temporary placements during a trial.
    U blocked[S];
    // Valid between the narrow and wide scans of this same position only.
    struct Saved {U mask;int s,a;};
    Saved saved[N];
    void toggle(int p){
        for(auto [g,m]:delta[p])blocked[g]^=m;
    }
    Search() { fill(board,board+N,-1); lines.init(); }

    int place(int x, int p) {
        ENSURE(board[x]<0 && !used[p/6] && (p&1)==hand[x]);
        board[x]=p; used[p/6]=true; ++count;
        for (int i=0;i<3;i++){
            auto [y,j]=edge[x][i];
            if (board[y]<0) continue;
            int a=physical[p][i], b=physical[board[y]][j];
            ENSURE(compatible[a][b]);
            for(int n=0;n<ink_count[a];n++) {
                int k=slot[a][n];
                if(!lines.join(3*x+ink[a][k],3*y+ink[b][10-k]))
                    return 11*(a%3)+k;
            }
        }
        return -1;
    }
    struct Row {
        int n=0,x[3],p[3];
        void add(int y,int q){x[n]=y;p[n++]=q;}
    };
    struct Menu {
        const Neighbours *nearby=nullptr; int x=-1,j=-1,sole=-1; bool ordered=false; vector<Row> rows;
    };
    // Candidate x faces y on y's side j. Which partners are supported
    // by y's existing other neighbours? A zero mask is a local contradiction.
    U outside(int y,int j,int a){
        int p=board[y];
        int b=cycle[a][0],c=cycle[a][1];
        auto [s,t]=legs[y][j];
        int i=board[s.y]<0?-1:rank_of[b][physical[board[s.y]][s.side]];
        int k=board[t.y]<0?-1:rank_of[c][physical[board[t.y]][t.side]];
        (void)j;
        return permits[a][(i+1)*(degree[c]+1)+k+1][frame[y][p%6/2]];
    }
    bool seat(int x,Menu &m,size_t limit){
        if(limit==1){
            for(int j=0;j<3;j++){
                auto [y,i]=edge[x][j];if(board[y]<0)continue;
                return noneOnSide(y,i,x,j,m);
            }
            return false;
        }
        return ordinary_seat(x,m,limit);
    }
    template<bool fixed=false>
    bool ordinary_seat(int x,Menu &m,size_t limit){
        int s=-1,a=-1,z[3];int n=0;
        for(int i=0;i<3;i++){
            auto [y,j]=edge[x][i];
            if(board[y]<0){z[i]=-1;continue;}
            int b=physical[board[y]][j];
            z[i]=b;n++;
            if(s<0 || degree[b]<degree[a]){s=i;a=b;}
        }
        if(s<0)return false;
        m.x=x;m.j=-1;m.nearby=nullptr;m.sole=n==1?s:-1;m.rows.clear();
        int h=hand[x];
        m.ordered=true;
        U mask=~U(0);
        if(n>1){
            int u=z[(s+(h?2:1))%3],v=z[(s+(h?1:2))%3];
            if(u>=0)mask&=follows[a][u];
            if(v>=0)mask&=precedes[a][v];
            if(!mask){return true;}
        }
        auto [y,j]=edge[x][s];
        mask&=outside(y,j,a);
        if(!mask){return true;}
        mask&=~blocked[indexOf[a]];
        if(fixed && x!=split && limit==3){
            saved[x].s=-1;
            if(n==1 && pop(mask)>=3){
                saved[x]={mask,s,a};
                return false;
            }
        }
        const Ranks &table=ranks[h][s][a];
        m.ordered=table.ordered;
        for(;mask;mask&=mask-1){
            auto [p,own]=table.item[low(mask)];
            if((!fixed && used[own]) || (x==split && issued[p]))continue;
            if(n>1){
                bool ok=true;
                // The known primary partner and surviving two-edge masks
                // guarantee all rank contributions at the chosen pose.
                int idx=advance_star[physical[p][s]][a];
                for(int i=0;i<3 && ok;i++)if(i!=s && z[i]>=0){
                    int e=physical[p][i];
                    auto w=edge[x][i];
                    ok=outside(w.y,w.side,z[i])&rankBit[z[i]][e];
                    idx+=advance_star[e][z[i]];
                }
                if(!ok)continue;
                if(!(stars[p/6][idx]&bit(frame[x][p%6/2])))continue;
            }
            if(m.rows.size()+1>=limit)return false;
            Row r{};r.add(x,p);m.rows.push_back(r);
        }
        return true;
    }
    // Slots in the arc table are physical directed sides facing
    // clockwise into the fan. A fixed seat determines a 9-bit code.
    // In a contiguous gap whose missing seats have no external contacts,
    // each new tile must satisfy precisely its two ring contacts. The
    // remaining tests apply to the fixed tile at each end of the gap.
    template<unsigned holes,bool witness>
    bool openWalk(const Vertex &v,ArcList list,Menu &m,size_t limit,
                  int touch,unsigned query){
        static_assert(holes==3 || holes==6 || holes==7);
        constexpr int start=holes&1?2:holes&2?3:4;
        constexpr int end=holes&4?4:holes&2?3:2;
        constexpr unsigned bits=((holes&1)?0:511u)|((holes&2)?0:511u<<9)|((holes&4)?0:511u<<18);
        int l=v.cell[start-1],r=v.cell[end+1];
        int j=(v.in[start-1]+(hand[l]?2:1))%3,t=v.in[end+1];
        int a=physical[board[l]][j],b=physical[board[r]][t];
        U left=outside(l,j,a),right=outside(r,t,b);
        if(!left || !right)return true;
        U frameMask=starroute[v.cell[0]][v.in[0]].key;
        if(limit>1)m.nearby=&nearRing[v.cell[0]][v.in[0]][holes][touch>>1];
        unsigned pending[32];
        size_t n=0;
        for(int i=list.first+list.length;i-->list.first;){
            const auto &s=gaps[i];
            if((s.word&bits)!=query)continue;
            int conflict=int((holes&1)&&used[s.pieces[0]]) |
                         int((holes&2)&&used[s.pieces[1]]) |
                         int((holes&4)&&used[s.pieces[2]]);
            if(conflict)continue;
            if(!(s.plain&frameMask))continue;
            int lrank=start==2 ? int((s.plain>>48)&63) : int(s.first3);
            int rrank=end==4 ? int((s.plain>>54)&63) : int((s.word>>27)|((s.plain>>60)<<5));
            if(int(!(left&bit(lrank))) | int(!(right&bit(rrank))))continue;
            bool ok=true;
            for(int k=start;k<=end;k++)if(v.cell[k]==split){
                int p=orient[hand[split]][v.in[k]][(s.word>>((k-2)*9))&511];
                if(issued[p])ok=false;
            }
            if(!ok)continue;
            if(witness || n+1>=limit)return false;
            pending[n++]=s.word;
        }
        for(size_t p=0;p<n;p++){
            unsigned word=pending[p];
            Row row{};
            for(int k=start;k<=end;k++){
                int x=v.cell[k];
                row.add(x,orient[hand[x]][v.in[k]][(word>>((k-2)*9))&511]);
            }
            m.rows.push_back(row);
        }
        return true;
    }
    // The seven nonempty vacancy patterns include gaps with exterior
    // contacts and disconnected gaps. Use the full tests for those.
    template<unsigned holes, bool witness>
    bool six(const Vertex &v,ArcList list,Menu &m,size_t limit) {
        const auto &route=starroute[v.cell[0]][v.in[0]];
        constexpr int fill=holes<<2;
        constexpr int check=fill|(fill<<1)|(fill>>1);
        constexpr unsigned bits=((holes&1)?0:511u)|((holes&2)?0:511u<<9)|((holes&4)?0:511u<<18);
        int q[6];
        unsigned query=0;
        for(int k=1;k<6;k++)if(!(fill&(1<<k))){
            q[k]=board[v.cell[k]];
            if(k>1 && k<5)query|=unsigned(physical[q[k]][v.in[k]])<<((k-2)*9);
        }
        int touch=0;
        for(int k=1;k<6;k++)if((check&(1<<k)) && board[route.dest[k].y]>=0)touch|=1<<k;
        if constexpr(holes==3 || holes==6 || holes==7){
            if(!(touch&fill))return openWalk<holes,witness>(v,list,m,limit,touch,query);
        }
        if(limit>1)m.nearby=&nearRing[v.cell[0]][v.in[0]][holes][touch>>1];
        for(int i=list.first+list.length;i-->list.first;){
            const auto &s=stubs[i];
            if((s.word&bits)!=query)continue;
            if(((holes&1)&&used[s.pieces[0]])||((holes&2)&&used[s.pieces[1]])||
               ((holes&4)&&used[s.pieces[2]]))continue;
            Row row{};
            bool ok=true;
            for(int k=2;k<5;k++)if(fill&(1<<k)){
                int x=v.cell[k],p=orient[hand[x]][v.in[k]][(s.word>>((k-2)*9))&511];
                if(x==split && issued[p]){ok=false;break;}
                q[k]=p;
                if(!witness)row.add(x,p);
            }
            if(!ok)continue;
            int need=check;
            if(s.plain&route.key)need=touch;
            else if(check==62 && !touch)continue;
            for(int k=1;k<6;k++)if(need&(1<<k)){
                int y=v.cell[k],p=q[k],z=(v.in[k]+(hand[y]?1:2))%3;
                auto [w,j]=route.dest[k];
                int idx=s.base[k-1];
                if(board[w]>=0){
                    int a=physical[p][z],b=physical[board[w]][j];
                    int plus=advance_star[a][b];
                    if(plus<0){ok=false;break;}
                    idx+=plus;
                    if((fill&(1<<k)) && !(outside(w,j,b)&rankBit[b][a])){ok=false;break;}
                }
                if(!(stars[p/6][idx]&bit(frame[y][p%6/2]))){ok=false;break;}
            }
            if(!ok)continue;
            if(witness || m.rows.size()+1>=limit)return false;
            m.rows.push_back(row);
        }
        return true;
    }
    template<bool witness> bool six_cases(const Vertex &v,ArcList list,Menu &m,size_t limit){
        int fill=(board[v.cell[2]]<0)|((board[v.cell[3]]<0)<<1)|((board[v.cell[4]]<0)<<2);
        switch(fill){
        case 1:return six<1,witness>(v,list,m,limit);
        case 2:return six<2,witness>(v,list,m,limit);
        case 3:return six<3,witness>(v,list,m,limit);
        case 4:return six<4,witness>(v,list,m,limit);
        case 5:return six<5,witness>(v,list,m,limit);
        case 6:return six<6,witness>(v,list,m,limit);
        case 7:return six<7,witness>(v,list,m,limit);
        default:return false;
        }
    }
    bool ring_check(const Vertex &v,ArcList list,Menu &m,size_t limit){
        int q[6]={},fill=0;
        unsigned mask=0,query=0;
        for(int k=1;k<v.n;k++){
            int x=v.cell[k];
            q[k]=board[x];
            if(q[k]<0)fill|=1<<k;
            else if(k>1 && k<v.n-1){
                const int shift=(k-2)*9;
                mask|=511u<<shift;query|=unsigned(physical[q[k]][v.in[k]])<<shift;
            }
        }
        int check=fill|(fill<<1)|(fill>>1);
        for(int i=list.first+list.length-1;i>=list.first;i--){
            const auto &s=stubs[i];
            if((s.word&mask)!=query){continue;}
            if(((fill&4)&&used[s.pieces[0]])||((fill&8)&&used[s.pieces[1]])||
               ((fill&16)&&used[s.pieces[2]])){continue;}
            Row row{};
            bool ok=true;
            for(int k=2;k<v.n-1;k++)if(fill&(1<<k)){
                int x=v.cell[k],p=orient[hand[x]][v.in[k]][(s.word>>((k-2)*9))&511];
                if(x==split && issued[p]){ok=false;break;}
                q[k]=p;row.add(x,p);
            }
            if(!ok)continue;
            for(int k=1;k<v.n;k++)if(check&(1<<k)){
                int y=v.cell[k],p=q[k],z=(v.in[k]+(hand[y]?1:2))%3;
                auto [w,j]=edge[y][z];
                int idx=s.base[k-1];
                if(board[w]>=0){
                    int a=physical[p][z],b=physical[board[w]][j];
                    int plus=advance_star[a][b];
                    if(plus<0){ok=false;break;}
                    idx+=plus;
                    if((fill&(1<<k)) && !(outside(w,j,b)&rankBit[b][a])){ok=false;break;}
                }
                if(!(stars[p/6][idx]&bit(frame[y][p%6/2]))){ok=false;break;}
            }
            if(!ok){continue;}
            if(m.rows.size()+1>=limit)return false;
            m.rows.push_back(row);
        }
        return true;
    }
    // Enumerate the same unfilled cells in the same order as Gold.fan.
    // 33 is a deliberately unlisted corner and conveys no information.
    bool corner(int x,int j,Menu &m,size_t limit) {
        const auto &v=vertex[x][j];
        int l=v.cell[v.n-1],r=v.cell[1];
        if(board[l]<0 || board[r]<0)return false;
        bool open=false;
        for(int i=2;i<v.n-1;i++)if(board[v.cell[i]]<0)open=true;
        if(!open)return false;
        int e=physical[board[x]][j], f=next_side(e);
        int a=rank_of[e][physical[board[l]][edge[x][j].side]];
        int b=rank_of[f][physical[board[r]][v.in[1]]];
        ENSURE(a>=0 && b>=0);
        auto list=arc[v.n-4][e][a*degree[f]+b];
        if(list.length==33)return false;
        m.x=x;m.j=j;m.rows.clear();m.nearby=nullptr;
        if(v.n==6)return limit==1?six_cases<true>(v,list,m,1):six_cases<false>(v,list,m,limit);
        return ring_check(v,list,m,limit);
    }
    struct Leaf {
        int op=-1,id=-1;
        void append(Tape &out) const {
            ENSURE(op>=0);
            out.push_back(op);
            if(id>=0)out.push_back(id);
        }
    };
    struct Trial {
        Search &s; const Row &r; int n=0,sp; Leaf loop;
        Trial(Search &solver,const Row &row):s(solver),r(row),sp(s.lines.n){
            while(n<r.n){
                int k=s.place(r.x[n],r.p[n]);n++;
                if(k>=0){loop={160+k,r.x[n-1]};break;}
            }
        }
        ~Trial(){
            for(int i=0;i<n;i++){s.used[r.p[i]/6]=false;s.board[r.x[i]]=-1;--s.count;}
            s.lines.reset(sp);
        }
    };
    bool noneOnSide(int x,int i,int y,int j,Menu &tmp){
        if(board[edge[y][(j+1)%3].y]>=0 || board[edge[y][(j+2)%3].y]>=0)return ordinary_seat(y,tmp,1);
        int b=physical[board[x]][i];
        U mask=outside(x,i,b)&~blocked[indexOf[b]];
        for(;mask;mask&=mask-1){
            auto [p,t]=ranks[hand[y]][j][b].item[low(mask)];
            if(!used[t] && (y!=split || !issued[p]))return false;
        }
        return true;
    }
    bool replay(const unsigned char *&cur,const unsigned char *end,Menu &scratch) {
        if(cur>=end || count>=N)return false;
        int op=*cur++;
        if(op<N){
            if(board[op]>=0 || !seat(op,scratch,P+1))return false;
            if(scratch.rows.size()>size_t(end-cur))return false;
            if(scratch.rows.size()>1)
                sort(scratch.rows.begin(),scratch.rows.end(),[](const Row&a,const Row&b){
                    return physical[a.p[0]][0]<physical[b.p[0]][0];
                });
        }else{
            if(op<193 || op>=196 || cur>=end)return false;
            int id=*cur++;
            if(id>=N || board[id]<0 || !corner(id,op-193,scratch,33))return false;
            if(scratch.rows.size()>size_t(end-cur))return false;
        }
        if(scratch.rows.empty())return true;
        Menu next;
        for(const Row &r:scratch.rows){
            Trial z(*this,r);
            if(z.loop.op>=0){
                if(count+r.n-z.n>=N || end-cur<2 || cur[0]!=z.loop.op || cur[1]!=z.loop.id)return false;
                cur+=2;
            }else if(!replay(cur,end,next))return false;
        }
        return true;
    }
    bool lift(size_t top,size_t start,Menu &scratch){
        if(!lift_limit || tape.size()-start>size_t(lift_limit))return false;
        auto cur=(const unsigned char *)tape.data()+start;
        auto end=tape.data()+tape.size();
        if(!replay(cur,end,scratch) || cur!=end)return false;
        memmove(tape.data()+top,tape.data()+start,tape.size()-start);
        tape.resize(top+tape.size()-start);
        return true;
    }
    bool prove() {
        Frontier front;
        for(int x=0;x<N;x++)if(board[x]>=0)front.add(x);
        fill(blocked,blocked+groups,0);
        for(int k=0;k<N;k++)if(used[k])toggle(k);
        return descend(front,nullptr);
    }
    // Store the whole refutation for a selected small neighbouring fan.
    // This buffer never crosses into the Lean reader. Only regular opcodes do.
    struct Mini {
        unsigned char ops[2+2*3];
        unsigned char size;
        void begin(int x,int j){size=0;ops[size++]=193+j;ops[size++]=x;}
        void add(Leaf item){ops[size++]=item.op;if(item.id>=0)ops[size++]=item.id;}
        void emit(Tape &out)const{out.insert(out.end(),ops,ops+size);}
    };
    using Bank=array<Mini,64>;
    Leaf quick(const Row &v,Menu &tmp,const Neighbours *plan){
        for(int i=0;i<v.n;i++){board[v.x[i]]=v.p[i];used[v.p[i]/6]=true;}
        Leaf leaf;
        if(plan){
            for(int i=0;i<plan->count;i++){
                int y=plan->seats[i];
                if(seat(y,tmp,1)){leaf={y,-1};break;}
            }
            if(leaf.op<0)for(int i=0;i<plan->n;i++){
                auto [x,j]=plan->fans[i];
                if(corner(x,j,tmp,1)){leaf={193+j,x};break;}
            }
        }else{
        for(int i=0;i<v.n && leaf.op<0;i++){
            int x=v.x[i];
            for(auto [y,j]:edge[x])if(board[y]<0 && seat(y,tmp,1)){leaf={y,-1};break;}
        }
        for(int i=0;i<v.n && leaf.op<0;i++){
            int x=v.x[i];
            for(auto [y,j]:edge[x])if(board[y]>=0){
                if(corner(y,j,tmp,1)){leaf={193+j,y};break;}
                int other=(j+(hand[y]?1:2))%3;
                if(corner(y,other,tmp,1)){leaf={193+other,y};break;}
            }
            for(int j=0;j<3 && leaf.op<0;j++)if(corner(x,j,tmp,1)){leaf={193+j,x};break;}
        }
        }
        for(int i=0;i<v.n;i++){board[v.x[i]]=-1;used[v.p[i]/6]=false;}
        return leaf;
    }
    Leaf refute(int x,int j,Menu &tmp,Mini &b,int &follow,Leaf &found){
        if(found.op>=0){
            if(corner(x,j,tmp,1))return {193+j,x};
            return {};
        }
        if(!corner(x,j,tmp,3+1))return {};
        if(tmp.rows.empty())return {193+j,x};
        static thread_local Menu extra;
        b.begin(x,j);
        for(auto &v:tmp.rows){
            auto l=quick(v,extra,tmp.nearby);
            if(l.op<0){
                // A completion using this corner must take the final
                // row if all earlier rows have been refuted. Count its
                // seats as an ordering hint. Any selected descendant
                // still needs a complete certificate of its own.
                if(&v==&tmp.rows.back())follow=max(follow,v.n);
                return {};
            }
            b.add(l);
        }
        found={196,-1};
        return {};
    }
    Leaf both(int x,int j,Menu &tmp,Mini &b,int &follow,Leaf &found){
        auto l=refute(x,j,tmp,b,follow,found);
        if(l.op>=0)return l;
        return refute(x,(j+(hand[x]?1:2))%3,tmp,b,follow,found);
    }
    Leaf after(const Row &r,int s,Menu &tmp,Mini &b,int &follow){
        Leaf found;
        if(s>=0){
            int x=r.x[0];
            for(int i=0;i<3;i++)if(i!=s){
                auto [y,j]=edge[x][i];if(noneOnSide(x,i,y,j,tmp))return {y,-1};
            }
            auto [y,j]=edge[x][s];
            auto l=both(y,j,tmp,b,follow,found);if(l.op>=0)return l;
            return found;
        }
        for(int i=0;i<r.n;i++){
            int x=r.x[i];
            for(auto [y,j]:edge[x])if(board[y]<0 && seat(y,tmp,1))return {y,-1};
        }
        for(int i=0;i<r.n;i++){
            int x=r.x[i];
            for(auto [y,j]:edge[x])if(board[y]>=0){
                auto l=both(y,j,tmp,b,follow,found);
                if(l.op>=0)return l;
            }
            for(int j=0;j<3;j++){
                auto l=refute(x,j,tmp,b,follow,found);
                if(l.op>=0)return l;
            }
        }
        return found;
    }
    Leaf fused(const Row &r,int s,Menu &tmp,Mini &b,int &follow,const Neighbours *plan){
        // With a sole contact and no arc that returns to it, a fresh
        // tile cannot close a circuit. Any selected child is still installed
        // with Trial before its own proof is generated.
        if(s>=0 && !returns[physical[r.p[0]][s]]){
            int x=r.x[0],p=r.p[0];
            board[x]=p;used[p/6]=true;++count;
            Leaf l=after(r,s,tmp,b,follow);
            --count;board[x]=-1;used[p/6]=false;
            return l;
        }
        Trial t(*this,r);
        if(t.loop.op>=0)return count+r.n-t.n<N?t.loop:Leaf{};
        if(plan){
            for(int i=0;i<plan->count;i++){
                int y=plan->seats[i];
                if(seat(y,tmp,1))return {y,-1};
            }
            Leaf found;
            for(int i=0;i<plan->n;i++){
                auto [x,j]=plan->fans[i];
                auto l=refute(x,j,tmp,b,follow,found);
                if(l.op>=0)return l;
            }
            return found;
        }
        return after(r,s,tmp,b,follow);
    }
    bool descend(const Frontier &front,const Row *last) {
        if(work>=budget || count==N)return false;
        ++work;
        struct Frame { Menu best,m,tmp; vector<Leaf> dead,now; Bank store[2]; };
        static thread_local Frame pool[N];
        Frame &f=pool[count];
        auto *kept=&f.store[0],*active=&f.store[1];
        Menu &best=f.best,&m=f.m,&tmp=f.tmp;
        vector<Leaf> &dead=f.dead,&now=f.now;
        best.x=-1;best.j=-1;best.sole=-1;best.rows.clear();
        m.rows.clear();tmp.rows.clear();dead.clear();now.clear();
        // This changes the untrusted choice of proof only. The caller still
        // emits a child or an immediate refutation for every row of best.
        size_t limit=P+1;
        int bestScore=0;
        // A row adding more positions, or forcing more next, often
        // takes less work to refute. This estimate only chooses a proof.
        constexpr int positionCost[4]={0,9,6,4};
        constexpr int continuationCost[4]={4,3,2,1};
        int bestDist=N;
        auto consider=[&](){
            // If the seat is unreachable, prefer a split that brings
            // the proof closest to it. A corner may fill several seats.
            int near=N;
            if(TOWARD && board[split]<0 && !m.rows.empty()){
                const Row &r=m.rows.front();
                for(int i=0;i<r.n;i++)near=min(near,dist[split][r.x[i]]);
            }
            now.clear();
            size_t live=0;
            int sum=0;
            for(const Row &r:m.rows){
                ENSURE(now.size()<active->size());
                int follow=0;
                Leaf l=fused(r,m.j<0?m.sole:-1,tmp,(*active)[now.size()],follow,m.nearby);
                now.push_back(l);
                if(l.op>=0)continue;
                sum+=positionCost[r.n]*continuationCost[follow];
                ++live;
                if(live<2 || best.x<0)continue;

                // The first menu tests the disputed seat, when reachable.
                // A direct contradiction or a forced step may precede it.
                // An unrelated open split may not. If we abandon this
                // contender no partial list can replace the winning menu.
                if(TARGET && board[split]<0 && best.x==split)return;
                if(near!=bestDist){
                    if(near>bestDist)return;
                    continue;
                }
                if(!GROWTH){
                    if(live>=limit)return;
                    continue;
                }

                // Every additional survivor has a positive estimated
                // cost. Only abandon a losing contender, never a proof row.
                if(sum>bestScore || (sum==bestScore && m.rows.size()<=best.rows.size()))return;
            }
            bestScore=sum;
            bestDist=near;
            swap(dead,now);
            swap(active,kept);
            swap(best,m);
            limit=live;
        };
        // Try to spend one instruction first. A cheap successful witness is
        // reusable in any context where that same menu still has <=1 row.
        U neighbourhood[limbs]={};
        if(last)for(int j=0;j<last->n;j++)
            for(int i=0;i<limbs;i++)neighbourhood[i]|=nearLast[last->x[j]][i];
        unsigned short overflow[3*N];
        int nOverflow=0;
        U pending[limbs]={};
        bool revisit=false;
        if(board[split]<0){
            if(ordinary_seat<true>(split,m,3))consider();
            else revisit=true;
        }
        // When the three anchor poses are installed and the corner
        // still has room, the only response before m.x is set is the
        // unlisted sentinel. This depends only on the three fixed poses.
        // An overflow after m.x is set must be reconsidered as usual.
        U dropped[words]={};
        for(int i=0;i<words && limit>1;i++){
            const auto &table=front.sides.mark;
            U mask=table[0][i]&table[1][i]&table[2][i];
            mask&=~(table[3][i]&table[4][i]&table[5][i]);
            mask&=~front.unlisted[i];

            for(;mask && limit>1;mask&=mask-1){
                int id=64*i+low(mask),x=id/3,j=id%3;
                m.x=-1;
                if(corner(x,j,m,3))consider();
                else if(m.x>=0)overflow[nOverflow++]=id;
                else dropped[i]|=bit(id%64);
            }
        }
        for(int i=0;i<limbs && limit>1;i++){
            U mask=front.one[i]&~front.taken[i];
            for(;mask && limit>1;mask&=mask-1){
                int x=64*i+low(mask);
                if(x==split)continue;
                if(ordinary_seat<true>(x,m,3))consider();
                else pending[i]|=bit(x%64);
            }
        }
        if(limit>1 && revisit && ordinary_seat<true>(split,m,P+1))consider();
        for(int i=0;i<nOverflow && limit>1;i++){
            int code=overflow[i];
            if(corner(code/3,code%3,m,32))consider();
        }
        // A wide one-contact menu is already available as a mask from
        // the first pass. Delay expanding it into rows until it wins.
        auto singly=[&](int x){
            auto u=saved[x];
            if(u.s<0){if(ordinary_seat<true>(x,m,P+1))consider();return;}
            const auto &tab=ranks[hand[x]][u.s][u.a];
            size_t width=pop(u.mask);
            int near=(TOWARD && board[split]<0)?dist[split][x]:N;
            size_t live=0;
            int sum=0;
            now.clear();
            Row r{};r.add(x,0);
            for(U w=u.mask;w;w&=w-1){
                r.p[0]=tab.item[low(w)].pose;
                int follow=0;
                Leaf l=fused(r,u.s,tmp,(*active)[now.size()],follow,nullptr);
                now.push_back(l);
                if(l.op>=0)continue;
                sum+=positionCost[1]*continuationCost[follow];
                ++live;
                if(live<2 || best.x<0)continue;
                if(TARGET && board[split]<0 && best.x==split)return;
                if(near!=bestDist){
                    if(near>bestDist)return;
                    continue;
                }
                if(!GROWTH){
                    if(live>=limit)return;
                    continue;
                }
                if(sum>bestScore || (sum==bestScore && width<=best.rows.size()))return;
            }
            best.x=x;best.j=-1;best.sole=u.s;best.nearby=nullptr;best.ordered=tab.ordered;
            best.rows.clear();
            for(U w=u.mask;w;w&=w-1){
                r.p[0]=tab.item[low(w)].pose;
                best.rows.push_back(r);
            }
            bestScore=sum;
            bestDist=near;
            swap(dead,now);
            swap(active,kept);
            limit=live;
        };
        auto wider=[&](int scope){
            for(int i=0;i<limbs && limit>1;i++){
                U mask=pending[i]&(scope==1?neighbourhood[i]:scope==-1?~neighbourhood[i]:~U(0));
                for(;mask && limit>1;mask&=mask-1){
                    singly(64*i+low(mask));
                }
            }
        };
        if(last && board[split]>=0){
            wider(1);
            if(limit>2)wider(-1);
        }else wider(0);
        if(best.x<0)return false;
        size_t top=tape.size(),remaining=limit;
        if(best.j>=0)tape.push_back(193+best.j);
        tape.push_back(best.x);
        // A short proof and a regular recursive proof both
        // use the ordinary proof alphabet. Only an independent successful
        // replay at the parent can replace larger parts of this argument.
        unsigned char order[64];
        const bool reorder=best.j<0 && !best.ordered;
        if(reorder)for(size_t j=0;j<best.rows.size();j++){
            int k=physical[best.rows[j].p[0]][0];size_t h=j;
            for(;h>0 && physical[best.rows[order[h-1]].p[0]][0]>k;--h)order[h]=order[h-1];
            order[h]=j;
        }
        for(size_t q=0;q<best.rows.size();q++){
            size_t i=reorder?order[q]:q;
            if(dead[i].op==196){(*kept)[i].emit(tape);continue;}
            if(dead[i].op>=0){dead[i].append(tape);continue;}
            size_t first=tape.size();
            {
                Trial a(*this,best.rows[i]);
                if(a.loop.op>=0)return false;
                Frontier child=front;
                for(int k=0;k<words;k++)child.unlisted[k]|=dropped[k];
                const Row &r=best.rows[i];
                for(int j=0;j<r.n;j++)child.add(r.x[j]);
                for(int j=0;j<r.n;j++)toggle(r.p[j]/6);
                if(!descend(child,&r))return false;
                for(int j=0;j<r.n;j++)toggle(r.p[j]/6);
            }
            ENSURE(remaining>0);--remaining;
            // No placement introduced by the child remains active here.
            if(lift(top,first,tmp))return true;
        }
        ENSURE(remaining==0);
        return true;
    }
};

// A bounded batch has one immutable copy of the tables and the input.
// Only the worker that claims a packet can populate it. The output cursor
// advances over complete packets in input order, regardless of completion order.
#include <atomic>
#include <chrono>
#include <future>
#include <limits>
#include <mutex>
#include <stdexcept>
using Clock = chrono::steady_clock;

struct Batch {
    Tape input;
    vector<size_t> offsets{0};

    explicit Batch(const char *path) {
        ifstream file(path, ios::binary | ios::ate);
        const auto length = file.tellg();
        ENSURE(length > 0);
        input.resize(size_t(length));
        file.seekg(0);
        file.read(reinterpret_cast<char *>(input.data()), length);
        ENSURE(file);
        // Validate every variable-length field before giving out any work.
        // Lean independently decodes the original rows and the framed proofs.
        for (size_t pos = 0; pos < input.size();) {
            const int k = input[pos];
            ENSURE(k > 0 && k < N && input.size()-pos >= size_t(4+3*k));
            pos += 1+3*k;
            ENSURE(input[pos] < N);
            const int m = input[pos+1] + 256*input[pos+2];
            ENSURE(m <= P/2 && input.size()-pos >= size_t(3+2*m));
            pos += 3+2*m;
            offsets.push_back(pos);
        }
    }

    size_t count() const { return offsets.size()-1; }

    int append(size_t i, Tape &out) const {
        const auto *p = input.data()+offsets[i];
        auto word = [&]() { int x = p[0]+256*p[1]; p += 2; return x; };
        Search s;
        int k = *p++;
        for (int j = 0; j < k; ++j) {
            int x = *p++;
            int pose = word();
            ENSURE(x < N && pose < P && s.place(x,pose) < 0);
        }
        s.split = *p++;
        ENSURE(s.board[s.split] < 0);
        int m = word();
        for (int j = 0; j < m; ++j) {
            int pose = word();
            ENSURE(pose < P && !s.issued[pose]);
            s.issued[pose] = true;
        }
        ENSURE(p == input.data()+offsets[i+1]);
        s.budget = 4194304;
        if (!s.prove() || s.tape.empty())
            throw runtime_error("unproved decision "+to_string(i));
        ENSURE(s.tape.size() <= numeric_limits<uint32_t>::max());
        uint32_t len = uint32_t(s.tape.size());
        for (int j = 0; j < 4; ++j) out.push_back((len >> (8*j)) & 255);
        out.insert(out.end(),s.tape.begin(),s.tape.end());
        return s.work;
    }
};

struct Totals {
    size_t rows = 0, packets = 0;
    uint64_t visits = 0, bytes = 0;
    double finish = 0;
};

static int generate_batch(const char *source, const char *output, size_t limit) {
    const Batch batch(source);
    const size_t workers = min(limit,batch.count());
    ENSURE(workers > 0);
    // At most 32 rows per claim. Keep tiny batches divisible among workers.
    const size_t width = clamp<size_t>(batch.count()/workers/8,1,32);
    const size_t packets = (batch.count()-1)/width+1;
    vector<Tape> pending(packets);
    atomic<size_t> next{0};
    size_t written = 0;
    mutex publish;
    ofstream out(output,ios::binary);
    ENSURE(out);
    const auto start = Clock::now();
    auto produce = [&]() {
        Totals t;
        try {
            for (;;) {
                size_t id = next.fetch_add(1,memory_order_relaxed);
                if (id >= packets) break;
                const size_t first = id*width, last = min(first+width,batch.count());
                Tape result;
                result.reserve((last-first)*256);
                for (size_t i = first; i < last; ++i)
                    t.visits += batch.append(i,result);
                t.rows += last-first;
                t.bytes += result.size()-4*(last-first);
                ++t.packets;
                // Transfer ownership under the lock, then drain just the
                // ready prefix. No worker waits for a missing predecessor.
                lock_guard<mutex> lock(publish);
                ENSURE(id >= written && pending[id].empty() && !result.empty());
                pending[id].swap(result);
                while (written < packets && !pending[written].empty()) {
                    auto &block = pending[written++];
                    out.write(reinterpret_cast<const char *>(block.data()),block.size());
                    if (!out) throw runtime_error("certificate write failed");
                    Tape().swap(block);
                }
            }
        } catch (...) {
            next.store(packets,memory_order_relaxed);
            throw;
        }
        t.finish = chrono::duration<double>(Clock::now()-start).count();
        return t;
    };
    vector<future<Totals>> tasks;
    for (size_t w = 0; w < workers; ++w)
        tasks.push_back(async(launch::async,produce));
    Totals all;
    vector<Totals> stats;
    for (auto &task : tasks) {
        auto t = task.get();
        all.visits += t.visits;
        all.rows += t.rows;
        all.packets += t.packets;
        all.bytes += t.bytes;
        stats.push_back(t);
    }
    out.close();
    ENSURE(out && written == packets && all.packets == packets && all.rows == batch.count());
    cout << "{\"n\":" << all.rows << ",\"visits\":" << all.visits
         << ",\"bytes\":" << all.bytes << ",\"width\":" << width
         << ",\"packets\":" << packets << ",\"workers\":[";
    for (size_t i = 0; i < workers; ++i) {
        const auto &t = stats[i];
        if (i) cout << ',';
        cout << "{\"n\":" << t.rows << ",\"packets\":" << t.packets
             << ",\"visits\":" << t.visits << ",\"bytes\":" << t.bytes
             << ",\"finish\":" << t.finish << '}';
    }
    cout << "]}\n";
    return 0;
}

int main(int argc,char **argv) {
    ENSURE(argc == 5);
    try {
        int limit = stoi(argv[4]);
        ENSURE(limit > 0);
        surface(); distances(); read_catalogue("data/catalogue160.txt");
        tables(argv[1]); init_algebra(); fold(); init_rings(); precompute_neighbours();
        return generate_batch(argv[2],argv[3],size_t(limit));
    } catch (const exception &e) {
        cerr << "Generation failed. " << e.what() << '\n';
        return 1;
    }
}
