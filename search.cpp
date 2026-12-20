// Build digit masks for a block of products. Output: case k i left right, count k total.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <immintrin.h>
using namespace std;
using Z=__uint128_t;
string dec(Z x){return x<10?string(1,'0'+int(x)):dec(x/10)+char('0'+x%10);}
struct Rule {
 int p,q,h;
 bool ok(int x,int y) const {
   for(;y;y/=p,x/=p) if(x%p<y%p)return false;
   return true;
 }
};
constexpr int N=4096, D=10;
alignas(64) uint64_t T[D][513][N/64];
vector<Rule> rs,fs;
vector<Z> R;
int k,pos;
Z total;
void visit(Z a,int j){
 if(j>=0){
  Rule u=rs[j];
  for(int t=0;;++t){
   visit(a,j-1);
   if(t==u.h)break;
   if(a>~Z(0)/u.p)abort();
   a*=u.p;
  }
  return;
 }
 total+=R.size();
 auto tail=[a](Z b){
   if(a<Z(2*k) && b<Z(2*k) && a*b+pos<Z(2*k))return;
   for(auto u:rs){
     int q=u.p;
     while(q<=k)q*=u.p;
     if(!u.ok((uint64_t(a%q)*(b%q)+pos)%q,k))return;
   }
   cout<<"case "<<k<<" "<<pos<<" "<<dec(a)<<" "<<dec(b)<<endl;
 };
 if(R.size()!=N){for(Z b:R)tail(b);return;}
 uint64_t *m[D];
 for(int j=0;j<D;j++)m[j]=T[j][a%fs[j].q];
 for(int t=0;t<N/64;t+=8){
   __m512i v=_mm512_load_si512(m[0]+t);
   for(int j=1;j<D;j++)v=_mm512_and_si512(v,_mm512_load_si512(m[j]+t));
   unsigned nonzero=_mm512_test_epi64_mask(v,v);
   if(nonzero){
     alignas(64) uint64_t w[8];
     _mm512_store_si512(w,v);
     while(nonzero){
       int b=__builtin_ctz(nonzero);
       for(auto z=w[b];z;z&=z-1)tail(R[(t+b)*64+__builtin_ctzll(z)]);
       nonzero&=nonzero-1;
     }
   }
 }
}
void run(){
 rs.clear();fs.clear();
 vector<pair<pair<int,int>, Rule>> ranks;
 for(int p=2;p<=k;p++){
   int u=2;while(p%u)u++;if(u!=p)continue;
   int h=0;
   for(int q=p;q<=k && pos%q>=k%q;q*=p)++h;
   int q=p;while(q<=k && q*p<=512)q*=p;
   Rule c{p,q,h};
   rs.push_back(c);
   int f=1;
   for(int r=1;r<q;r*=p)f*=p-k/r%p;
   ranks.push_back({{f*100000/q,p},c});
 }
 sort(ranks.begin(),ranks.end(),[](auto a,auto b){return a.first<b.first;});
 for(auto v:ranks)fs.push_back(v.second);
 R={1};
 int j=int(rs.size())-1;
 for(;j>=0 && R.size()<N;--j){
   auto r=rs[j];if(r.h>1)break;
   if(r.h){
     int n=R.size();
     for(int s=0;s<n;s++)R.push_back(R[s]*r.p);
   }
 }
 if(R.size()==N){
   for(int d=0;d<D;d++){
     Rule f=fs[d];int q=f.q;bool ok[513];
     for(int t=0;t<q;t++)ok[t]=f.ok((t+pos)%q,k%q);
     int rem[N];for(int s=0;s<N;s++)rem[s]=R[s]%q;
     for(int x=0;x<q;x++){
       auto *row=T[d][x];fill_n(row,N/64,0);
       for(int s=0;s<N;s++)row[s>>6]|=uint64_t(ok[x*rem[s]%q])<<(s&63);
     }
   }
 }
 visit(1,j);
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 int a=stoi(argv[1]),b=stoi(argv[2]);
 if(a<1 || b<a || b>250)return 1;
 for(k=a;k<=b;k++){
   total=0;
   for(pos=0;pos<k;pos++)run();
   cout<<"count "<<k<<" "<<dec(total)<<endl;
 }
}
