// Single-threaded external cross-check of Section11.CRTBox.check. Not a Lean proof.
// clang++ -std=c++17 -O3 -Wall -Wextra -o check_crt check_crt.cpp && ./check_crt
#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>
#include <utility>
#include <stdexcept>
#include <cstdlib>
using namespace std;
using Big = __int128;
using Local = int64_t;
using Count = uint64_t;
using Dig = array<int,4>;
template<class I> using Vec = array<I,4>;
constexpr int M=37842, H=M/2, W=18500;
constexpr int primes[] = {7,2,3,17,53}, weight[] = {21624,18921,25228,35616,12138};
constexpr int aux[] = {5,11,19,23,31};
struct Row { int e,k; array<Count,7> paper; };
constexpr Row rows[] = {
  {0, 0,{105913196,3511827,47261,10789,9652,9330,3}},
  {0, 1,{ 53068888,1717379,17466, 3392,3216,3110,1}},
  {0, 3,{ 53233421,1700645,14152,   34,   0,   0,0}},
  {1, 0,{ 53107562,1700651,17551, 3403,3216,3110,1}},
  {1,-3,{106464423,3406008,27746,   84,   0,   0,0}},
  {1,-2,{ 53223571,1704188,13673,   33,   0,   0,0}}
};
void require(bool ok,const char* msg) { if(!ok) throw runtime_error(msg); }
constexpr Big bound(Big n) {
    // A product coordinate has at most seven signed terms.
    // The largest coordinate of D is verified <= 8 in every row.
    Big v=n;
    for(int i=0;i<6;++i) v*=7*n;
    return v*7*8;
}
static_assert(bound(52)<(Big(1)<<63));
static_assert(bound(W)<(Big(1)<<125)); // even adding two coordinates fits int128
Big mag(Big x){return x<0?-x:x;}
Big gcdBig(Big x,Big y){
    x=mag(x); y=mag(y);
    while(y) { Big r=x%y; x=y; y=r; }
    return x;
}
string decimal(Big n) {
    if(n<0) return "-"+decimal(-n);
    string s;
    do{ s.push_back(char('0'+n%10)); n/=10; }while(n);
    reverse(s.begin(),s.end());
    return s;
}
template<class I> Vec<I> prod(const Vec<I>& x,const Vec<I>& y){
    I m=x[1]*y[3]+x[2]*y[2]+x[3]*y[1];
    return {x[0]*y[0]+x[2]*y[3]+x[3]*y[2]-m,
            x[0]*y[1]+x[1]*y[0]+x[3]*y[3]-m,
            x[0]*y[2]+x[1]*y[1]+x[2]*y[0]-m,
            x[0]*y[3]+x[1]*y[2]+x[2]*y[1]+x[3]*y[0]-m};
}
template<class I> Vec<I> power(Vec<I> x,int n){
    Vec<I> a={1,0,0,0};
    while(n-->0) a=prod(a,x);
    return a;
}
template<class I> Vec<I> factor(const Row& r) {
    Vec<I> u=r.k<0?Vec<I>{0,-1,0,-1}:Vec<I>{1,1,0,0};
    return prod(power<I>({1,-1,0,0},r.e),power(u,abs(r.k)));
}
template<class I> Vec<I> value(const Vec<I>& d,const Dig& coords){
    Vec<I> a={coords[0],coords[1],coords[2],coords[3]};
    auto t=prod(a,a), s=prod(t,a);
    return prod(d,prod(prod(s,s),a));
}
// Independent convolution check on every vector reaching the exact test.
// Use X^5=1, then eliminate X^4 only once, after all multiplications.
Vec<Big> second_value(const Row& r, const Dig& coords) {
    array<Big,5> b{1,0,0,0,0};
    auto mul=[&](Dig v) {
        array<Big,5> c{};
        for(int i=0;i<5;i++) for(int j=0;j<4;j++) c[(i+j)%5]+=b[i]*v[j];
        b=c;
    };
    for(int i=0;i<7;i++) mul(coords);
    for(int i=0;i<r.e;i++) mul({1,-1,0,0});
    for(int i=0;i<abs(r.k);i++) mul(r.k<0?Dig{0,-1,0,-1}:Dig{1,1,0,0});
    return {b[0]-b[4],b[1]-b[4],b[2]-b[4],b[3]-b[4]};
}
bool allowed(const Row& r,Local x,Local y){
    return (r.e==0 && r.k==0 && (x%49==0 || y%49==0)) ||
           (r.e==0 && r.k==1 && (x-y)%49==0) ||
           (r.e==0 && r.k==3 && (x+y)%49==0) ||
           (r.e==1 && r.k==0 && (x+y)%49==0) ||
           (r.e==1 && r.k==-3 && (x%49==0 || y%49==0)) ||
           (r.e==1 && r.k==-2 && (x-y)%49==0);
}
bool sevenTest(const Row& r, const Vec<Local>& v){
    return v[2]%49==0 && v[3]%49==0 && !(v[0]%7==0 && v[1]%7==0) && allowed(r,v[0],v[1]);
}
bool localTest(int p,const Vec<Local>& v) {
    return v[2]%p==0 && v[3]%p==0 && !(v[0]%p==0 && v[1]%p==0);
}
bool harmless(const Vec<Big>& v){
    return v[2] || v[3] || gcdBig(v[0],v[1])!=1 ||
           !v[0] || !v[1] || v[0]+v[1]==0 || v[0]==v[1];
}
int rem(int x,int m){int r=x%m; return r<0?r+m:r;}
template<int P> int lookup(const Dig& a) {
    return ((rem(a[0],P)*P+rem(a[1],P))*P+rem(a[2],P))*P+rem(a[3],P);
}
struct Table {
    vector<Dig> entries;
    vector<unsigned char> ok;
    Table(const Row& r,int p,const Vec<Local>& d) : ok(p*p*p*p,0){
        int j=0;
        for(int a=0;a<p;a++) for(int b=0;b<p;b++)
        for(int c=0;c<p;c++) for(int t=0;t<p;t++,j++){
            Dig coords={a,b,c,t};
            auto v=value(d,coords);
            if(p==7 ? sevenTest(r,v) : localTest(p,v)){
                entries.push_back(coords);
                ok[j]=1;
            }
        }
        require(j==p*p*p*p,"column domain mismatch");
    }
};
int center(int x){return rem(x+H,M)-H;}
void check_crt(){
    int product=1;
    for(int i=0;i<5;i++){
        product*=primes[i];
        for(int j=0;j<5;j++) require(weight[i]%primes[j]==(i==j),"CRT weight mismatch");
    }
    require(product==M,"CRT modulus mismatch");
    for(int x=-H;x<H;x++){
        int combine=0;
        for(int i=0;i<5;i++) combine+=weight[i]*rem(x,primes[i]);
        require(center(combine)==x,"center/digits mismatch");
    }
    require(prod<Local>({1,1,0,0},{0,-1,0,-1})==Vec<Local>{1,0,0,0},"unit inverse mismatch");
    cout<<"CRT M="<<M<<" weights=21624,18921,25228,35616,12138. All 25 residues and "
        <<M<<" scalar centered round trips verified.\n";
    cout<<"Max absolute intermediate bound for local coefficients "<<decimal(bound(52))
        <<", exact coefficients "<<decimal(bound(W))<<".\n";
}
struct Stats {
    array<Count,7> count{};
    Count linear=0,bad=0;
    void show(const string& label) const{
        cout<<label; for(auto n:count)cout<<' '<<n;
        cout<<" (linear="<<linear<<", counterexamples="<<bad<<")\n";
    }
};
struct Result { Stats strict,closed; Count visited=0; };
Result run(int row_id){
    auto r=rows[row_id];
    auto d=factor<Local>(r);
    auto db=factor<Big>(r);
    for(int j=0;j<4;j++) require(mag(d[j])<=8 && d[j]==db[j],"factor bound violated");
    cout<<"\nrow "<<row_id<<" (epsilon,k)=("<<r.e<<','<<r.k<<") D=("<<d[0]<<','<<d[1]<<','
        <<d[2]<<','<<d[3]<<")\n";
    array<vector<Dig>,5> cols;
    array<vector<unsigned char>,5> masks;
    Count primary=1;
    cout<<"primary counts (7,2,3,17,53):";
    for(int i=0;i<5;i++){
        Table tab(r,primes[i],d);
        cols[i]=std::move(tab.entries);
        for(auto& vec:cols[i]) for(int& x:vec)x=(x*weight[i])%M;
        cout<<" "<<cols[i].size();
        primary*=cols[i].size();
    }
    cout<<" product="<<primary<<"\nauxiliary counts (5,11,19,23,31):";
    for(int i=0;i<5;i++){
        Table tab(r,aux[i],d);
        cout<<" "<<tab.entries.size();
        masks[i]=std::move(tab.ok);
    }
    cout<<endl;
    Result res;
    Stats &cs=res.strict,&cc=res.closed;
    // Every grid failing a primary condition satisfies the implication vacuously.
    // Cartesian product over the surviving columns. Reduce CRT sums modulo M
    // before centering. Residues in the inner two-term sum lie in [0,2M).
    array<int,2*M> cen{};
    for(int j=0;j<2*M;j++) cen[j]=center(j);
    for(const auto& e:cols[0])for(const auto& f:cols[1])
    for(const auto& g:cols[2])for(const auto& h:cols[3]){
        Dig left{};
        for(int j=0;j<4;j++)left[j]=(e[j]+f[j]+g[j]+h[j])%M;
        for(const auto& w:cols[4]){
            res.visited++;
            Dig a;
            a[0]=cen[left[0]+w[0]];
            if(a[0]<0 || a[0]>W)continue;
            a[1]=cen[left[1]+w[1]]; if(abs(a[1])>W)continue;
            a[2]=cen[left[2]+w[2]]; if(abs(a[2])>W)continue;
            a[3]=cen[left[3]+w[3]]; if(abs(a[3])>W)continue;
            bool strict=a[0]<W && abs(a[1])<W && abs(a[2])<W && abs(a[3])<W;
            cc.count[0]++; cs.count[0]+=strict;
            if(!masks[0][lookup< 5>(a)]) continue;
            cc.count[1]++; cs.count[1]+=strict;
            if(!masks[1][lookup<11>(a)]) continue;
            cc.count[2]++; cs.count[2]+=strict;
            if(!masks[2][lookup<19>(a)]) continue;
            cc.count[3]++; cs.count[3]+=strict;
            if(!masks[3][lookup<23>(a)]) continue;
            cc.count[4]++; cs.count[4]+=strict;
            if(!masks[4][lookup<31>(a)]) continue;
            cc.count[5]++; cs.count[5]+=strict;
            auto v=value(db,a);
            require(v==second_value(r,a),"exact convolution mismatch");
            if(!v[2] && !v[3]){
                cc.linear++; cs.linear+=strict;
                if(gcdBig(v[0],v[1])==1){
                    cc.count[6]++; cs.count[6]+=strict;
                    cout<<"  exact "<<(strict?"strict":"boundary")<<" beta=("<<a[0]<<','<<a[1]
                        <<','<<a[2]<<','<<a[3]<<") output=("<<decimal(v[0])<<','<<decimal(v[1])
                        <<",0,0) harmless="<<harmless(v)<<"\n";
                }
            }
            if(!harmless(v)){cc.bad++;cs.bad+=strict;}
        }
    }
    require(res.visited==primary,"incomplete primary traversal");
    cc.show("closed"); cs.show("strict");
    cout<<"published"; for(auto n:r.paper)cout<<" "<<n;
    cout<<" comparison="<<(cc.count==r.paper?"MATCH":"DIFFERENT")<<endl;
    return res;
}
int main(){
    cout<<"Independent C++17 arithmetic cross-check of Section11/CRTBox.lean, not a Lean proof.\n";
    cout<<"Counts: box, mod 5, mod 11, mod 19, mod 23, mod 31, exact primitive.\n";
    cout<<"Both require a0>=0. Strict |aj|<18500 (Lean); closed |aj|<=18500 (paper).\n";
    check_crt();
    Result sum;
    int matches=0;
    for(int i=0;i<6;i++){
        auto r=run(i);
        matches+=r.closed.count==rows[i].paper;
        sum.visited+=r.visited;
        for(int j=0;j<7;j++){
            sum.strict.count[j]+=r.strict.count[j];
            sum.closed.count[j]+=r.closed.count[j];
        }
        sum.strict.bad+=r.strict.bad; sum.closed.bad+=r.closed.bad;
        sum.strict.linear+=r.strict.linear; sum.closed.linear+=r.closed.linear;
    }
    cout<<"\nTotals. Surviving primary tuples visited="<<sum.visited<<"\n";
    sum.closed.show("closed"); sum.strict.show("strict");
    cout<<"Published rows matched="<<matches<<"/6. Strict counterexamples="<<sum.strict.bad<<endl;
    return (matches==6 && sum.strict.bad==0 && sum.closed.bad==0)?0:1;
}
