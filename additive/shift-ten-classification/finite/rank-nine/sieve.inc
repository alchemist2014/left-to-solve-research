// The order of coins and independent sign choices can be ignored in testing
// projected capacities: reversing a coin translates its subset-sum counts.
struct Sieve {
    int q=0,n=0,maximum=0,valid=0;
    std::array<int,9> classes{};
    std::unordered_map<U,unsigned> next_class;
    U codes[262]{};
    unsigned class_bits[262]{};
    void extend_sub(int i,U code,unsigned can) {
        if(i==n) {next_class[code]|=can;return;}
        const int r=classes[i];
        extend_sub(i+1,code+(U(1)<<(4*r)),can);
        extend_sub(i+1,code,can|(1u<<r));
    }
    void enumerate(int k,int first,const std::array<int,30>& multiplicity) {
        if(k==n) {
            for(int j=0;j<q;++j)if(multiplicity[j]>maximum)return;
            ++valid;extend_sub(0,0,0);return;
        }
        for(int r=first;r<=q/2;++r) {
            std::array<int,30> counts{};
            for(int j=0;j<q;++j)counts[j]=multiplicity[j]+multiplicity[j<r?j+q-r:j-r];
            classes[k]=r;enumerate(k+1,r,counts);
        }
    }
    void build(int rank,int mod,int quotient) {
        n=rank;q=quotient;maximum=mod/q;
        assert(mod%q==0 && q<30);
        for(int x=0;x<=mod/2;++x) {
            int r=x%q;r=std::min(r,q-r);
            codes[x]=U(1)<<(4*r);class_bits[x]=1u<<r;
        }
        std::array<int,30> counts{};counts[0]=1;enumerate(0,0,counts);
    }
};
