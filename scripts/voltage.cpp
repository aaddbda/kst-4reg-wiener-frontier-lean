// SA on cyclic covers. Full orbits have q vertices. A fixed vertex gets
// one incident orbit when q=4, two when q=2, or one plus a fixed mate for q=3.
#define main pt_main
#include "kst_pt_solver.cpp"
#undef main
struct Link{int a,b,z;};
struct Cover{
    int m,q,f,n,r;
    Link links[64];
    uint64_t rows[64]={};
    int id(int a,int i){return a<m?a*q+i:m*q+a-m;}
    bool flip(Link l,bool del){
        if(l.a>=m && l.b>=m) return false;
        if(l.a==l.b && (2*l.z)%q==0) return false;
        for(int i=0;i<q;i++){
            int u=id(l.a,i),v=id(l.b,(i+l.z)%q);
            if(!i && ((rows[u]>>v)&1)!=del) return false;
            rows[u]^=1ULL<<v;rows[v]^=1ULL<<u;
        }
        return true;
    }
    int energy(){
        int val=0;
        for(int a=0;a<m+f;a++){
            int u=id(a,0);
            uint64_t b2=rows[u]|gather4(rows[u],rows),b3=b2;
            for(uint64_t x=b2&~rows[u];x;x&=x-1)b3|=rows[__builtin_ctzll(x)];
            val+=(17-__builtin_popcountll(b2)+n-__builtin_popcountll(b3))*(a<m?q:1);
        }
        return val/2;
    }
    bool init(int N,int Q,int F,std::mt19937_64 &rnd){
        q=Q;n=N;f=F;m=(n-f)/q;
        std::vector<int> st;
        for(int a=0;a<m;a++)for(int i=0;i<4;i++)st.push_back(a);
        for(int j=0;j<f;j++)for(int i=0;i<4/q;i++)st.push_back(m+j);
        r=st.size()/2;
        for(int it=0;it<300;it++){
            std::fill(rows,rows+n,0);
            if(q==3)for(int j=0;j<f;j++)rows[m*q+j]|=1ULL<<(m*q+(j^1));
            std::shuffle(st.begin(),st.end(),rnd);
            int i=0;
            for(;i<r;i++){
                links[i]={st[2*i],st[2*i+1],int(rnd()%q)};
                if(!flip(links[i],false))break;
            }
            if(i==r)return true;
        }
        return false;
    }
    bool step(int& e,double t,std::mt19937_64 &rnd){
        int i=rnd()%r,j=rnd()%r;
        if(i==j)return false;
        Link x=links[i],y=links[j];
        if(rnd()&1)std::swap(y.a,y.b);
        Link p={x.a,y.b,int(rnd()%q)},s={y.a,x.b,int(rnd()%q)};
        if(rnd()%5==0){p=x;p.z=rnd()%q;s=links[j];}
        flip(links[i],true);flip(links[j],true);
        if(flip(p,false)){
            if(flip(s,false)){
                int w=energy();
                if(w<=e || std::generate_canonical<double,53>(rnd)<std::exp((e-w)/t)){
                    e=w;links[i]=p;links[j]=s;return true;
                }
                flip(s,true);
            }
            flip(p,true);
        }
        flip(links[i],false);flip(links[j],false);
        return false;
    }
};
int main(int argc,char** argv){
    if(argc!=5)return 2;
    int n=std::stoi(argv[1]),q=std::stoi(argv[2]),f=std::stoi(argv[3]),rounds=std::stoi(argv[4]);
    if(n<43||n>60||q<2||q>12||f<0||f>8||(n-f)%q||(f&&q>4)||f%2)return 2;
    std::mt19937_64 rnd(12345+n+q*100+f*10000);
    int best=100000,b=compute_b4(n);
    std::string tag="cover_"+std::to_string(n)+"_"+std::to_string(q)+"_"+std::to_string(f);
    auto start=std::chrono::steady_clock::now();
    for(int ep=0;ep<rounds;ep++){
        Cover c;
        if(!c.init(n,q,f,rnd))continue;
        int e=c.energy();
        double t=(0.75+0.35*(ep%4))*q;
        for(int i=0;i<90000;i++){
            t*=0.999970;
            if(!c.step(e,t,rnd)||e>=best)continue;
            Graph g;g.clear(n);
            for(int u=0;u<n;u++)for(int v=0;v<u;v++)if(c.rows[u]>>v&1)g.add_edge(u,v);
            if(!g.verify_simple_4reg())return 3;
            int diam,girth,p2,d4,c3,c4;
            int w=eval_metrics_full(g,diam,girth,p2,d4,c3,c4);
            if(w<=0||w-b>=best)continue;
            best=w-b;
            double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cout<<ep<<" "<<i<<" "<<w<<" "<<best<<" "<<dt<<std::endl;
            save_graph_json("receipts/"+tag+".json",g,w,b,best,diam,girth,p2,d4,c3,c4,dt,tag);
            if(best<=2*n-66)return 0;
        }
    }
    std::cout<<"done rounds="<<rounds<<" delta="<<best<<std::endl;
    return best>=100000?1:0;
}
