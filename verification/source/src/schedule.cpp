// Isolated timing prototype. Read schedule80 trace bodies in preorder.
// This is a translator only. It cannot decide whether an omitted reply is
// impossible. Each omission, including an entire terminal, goes to Lean.
#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <cstdint>
#include <algorithm>
using namespace std;
using Byte=unsigned char;
using Bytes=vector<Byte>;
static void need(bool valid){
    if(!valid)throw runtime_error("invalid frame or incomplete batch");
}
static unsigned read32(){
    Byte a[4];
    need(bool(cin.read(reinterpret_cast<char*>(a),4)));
    return unsigned(a[0]) | (unsigned(a[1])<<8) | (unsigned(a[2])<<16) | (unsigned(a[3])<<24);
}
static void put(Bytes& b,unsigned value,unsigned n){
    for(unsigned i=0;i<n;i++)b.push_back(Byte(value>>(8*i)));
}
static void writefile(ofstream& out,const Bytes& b){
    if(!b.empty())out.write(reinterpret_cast<const char*>(b.data()),b.size());
    need(out.good());
}
struct Frame {
    Bytes in,path,slots,rows,bounds,leaf;
    array<bool,160> fixed{},used{};
    unsigned nodes,tries,terminals,exits;
    size_t at=0;
    struct Span {size_t begin,end;};
    vector<Span> plan;
    unsigned next(){
        need(at+2<=in.size());
        unsigned val=in[at]+256u*in[at+1];
        at+=2;
        return val;
    }
    void take(unsigned x,unsigned p){
        need(x<160&&p<960&&!fixed[x]&&!used[p/6]);
        fixed[x]=true;used[p/6]=true;
        path.push_back(x);put(path,p,2);
    }
    void release(unsigned x,unsigned p){
        fixed[x]=false;used[p/6]=false;path.resize(path.size()-3);
    }
    void append(Bytes& buf){
        need(path.size()>=3&&path.size()<=480);
        buf.push_back(path.size()/3);
        buf.insert(buf.end(),path.begin(),path.end());
    }
    void visit(){
        need(nodes>0&&path.size()<480);--nodes;
        unsigned tag=next(),x=tag&255,k=tag>>8;
        size_t i=plan.size(),start=slots.size();
        append(slots);
        if(x==255){
            // A terminal with zero solutions still needs a proof of impossibility
            // for every completion of the explicit path. Use a vacant query
            // and an empty list of retained children. Never trust the board.
            need(k==0&&terminals>0);--terminals;
            put(leaf,unsigned(i),4);append(leaf);
            for(unsigned s=0;s<160;s++){
                unsigned p=next();
                need(p<960);put(leaf,p,2);
            }
            unsigned vacant=0;
            while(vacant<160&&fixed[vacant])++vacant;
            need(vacant<160);
            slots.push_back(vacant);put(slots,0,2);
            plan.push_back({start,slots.size()});
            return;
        }
        if(k==255)k=next();
        need(x<160&&!fixed[x]&&k>0&&k<=480&&k<=tries);
        tries-=k;
        plan.push_back({start,0});
        slots.push_back(x);
        size_t count=slots.size(),pos=count+2;
        slots.resize(pos+2*k);
        unsigned n=0;
        for(unsigned j=0;j<k;j++){
            unsigned word=next(),kind=word>>10,p=word&1023;
            need(kind<=7&&p<960);
            if(kind!=1&&kind!=7)continue;
            slots[pos++]=Byte(p);slots[pos++]=Byte(p>>8);++n;
            take(x,p);
            if(kind==1)visit();
            else{
                need(exits>0);--exits;
                append(bounds);
            }
            release(x,p);
        }
        slots[count]=Byte(n);slots[count+1]=Byte(n>>8);
        plan[i].end=pos;
    }
    void read(){
        size_t len=read32();
        nodes=read32();tries=read32();terminals=read32();exits=read32();
        need(0<len&&len<=64u*1024*1024&&nodes>0&&nodes<=len/2&&terminals<=nodes);
        in.resize(len);
        need(bool(cin.read(reinterpret_cast<char*>(in.data()),len)));
        unsigned depth=next();
        need(depth>0&&depth<160);
        for(unsigned i=0;i<depth;i++){
            unsigned x=next();unsigned p=next();
            take(x,p);
        }
        append(bounds);put(bounds,exits,4);
        visit();
        need(!nodes&&!tries&&!terminals&&!exits&&at==in.size());
        rows.reserve(slots.size());
        for(auto s:plan){
            need(s.begin<s.end&&s.end<=slots.size());
            rows.insert(rows.end(),slots.begin()+s.begin,slots.begin()+s.end);
        }
    }
};
int main(int argc,char** argv) {
    try{
        need(argc==4);
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        ofstream rows(argv[1],ios::binary),bounds(argv[2],ios::binary),leaf(argv[3],ios::binary);
        need(rows.good()&&bounds.good()&&leaf.good());
        unsigned jobs=read32();
        need(jobs>0);
        for(unsigned j=0;j<jobs;j++){
            Frame f;
            f.read();
            writefile(rows,f.rows);writefile(bounds,f.bounds);writefile(leaf,f.leaf);
        }
        need(cin.peek()==char_traits<char>::eof()&&cin.eof()&&!cin.bad());
        rows.close();bounds.close();leaf.close();
        need(rows.good()&&bounds.good()&&leaf.good());
        return 0;
    }catch(const exception& e){
        cerr<<e.what()<<"\n";
        return 1;
    }
}
