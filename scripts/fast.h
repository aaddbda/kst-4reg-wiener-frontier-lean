// Exact W on a simple degree-four graph. Each row of near2 is a closed ball.
// The ordinary full BFS is used on the rare input with diameter above four.
static inline uint64_t gather4(uint64_t x, const uint64_t rows[]) {
    auto a=rows[__builtin_ctzll(x)]; x&=x-1;
    auto b=rows[__builtin_ctzll(x)]; x&=x-1;
    auto c=rows[__builtin_ctzll(x)]; x&=x-1;
    return a|b|c|rows[__builtin_ctzll(x)];
}
static inline int eval_wiener(int n, const uint64_t adj[], int& tail, int& p2) {
    const uint64_t all=(1ULL<<n)-1;
    uint64_t near2[64];
    int cnt=0,miss=0;
    for(int i=0;i<n;i++){
        near2[i]=adj[i]|gather4(adj[i],adj);
        cnt+=__builtin_popcountll(near2[i])-5;
    }
    for(int i=0;i<n;i++){
        uint64_t far=all & ~gather4(adj[i],near2);
        miss+=__builtin_popcountll(far);
        while(far){
            int j=__builtin_ctzll(far);
            if(!(near2[i]&near2[j])) return slow_wiener(n,adj,tail,p2);
            far&=far-1;
        }
    }
    p2=cnt/2; tail=miss/2;
    return compute_b4(n)+6*n-p2+tail;
}
// Cayley graph of Z/nZ or a generalized Petersen graph plus another matching.
static bool seed_cycle(int n, std::mt19937_64& rng, Graph& g, bool two) {
    g.clear(n);
    const int m=two?n/2:n;
    int step=2+rng()%((m-1)/2-1), shift=1+rng()%(m-1);
    for(int i=0;i<m;i++){
        g.add_edge(i,(i+1)%m);
        if(two){
            g.add_edge(i+m,m+(i+step)%m);
            g.add_edge(i,i+m);
            g.add_edge(i,m+(i+shift)%m);
        } else g.add_edge(i,(i+step)%m);
    }
    return g.verify_simple_4reg();
}
