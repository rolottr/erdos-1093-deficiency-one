// Independent enumeration by the factorial ratio k! / (i! (k-1-i)!).
// Output: case k i factor factor, count k total
#include <bitset>
#include <vector>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <string>
#include <cstdint>
using namespace std;
using num=unsigned __int128;
num mul(num x,num y){
 num z;
 if(__builtin_mul_overflow(x,y,&z))throw overflow_error("product");
 return z;
}
string rep(num x){
 string s;
 do{s.push_back('0'+x%10);x/=10;}while(x);
 reverse(s.begin(),s.end());
 return s;
}
int main(int argc,char **argv){
 if(argc!=3)return 1;
 int low=stoi(argv[1]),high=stoi(argv[2]);
 if(low<=0 || high<low || high>250)return 1;
 for(int k=low;k<=high;k++){
  vector<int> ps,qs;
  vector<bool> seen(k+1);
  for(int p=2;p<=k;p++)if(!seen[p]){
   ps.push_back(p);
   for(int a=2*p;a<=k;a+=p)seen[a]=true;
   int q=p;
   while(q<=k){qs.push_back(q);q*=p;}
   qs.push_back(q);
  }
  reverse(ps.begin(),ps.end());
  sort(qs.begin(),qs.end(),[&](int a,int b){return int64_t(k%a)*b>int64_t(k%b)*a;});
  vector<int> mods;
  for(auto q:qs)if(q<=450 && k%q && mods.size()<9)mods.push_back(q);
  constexpr int W=8192;
  using Bits=bitset<W>;
  vector<vector<Bits>> masks;
  for(int q:mods)masks.emplace_back(q);
  num counted=0;
  for(int i=k-1;i>=0;i--){
   vector<vector<unsigned>> digits;
   vector<num> table(1,1);
   for(int p:ps){
    int e=0;
    for(int q=p;q<=k;q*=p)e+=k/q-i/q-(k-1-i)/q;
    if(!e)continue;
    vector<unsigned> opts{1};
    unsigned power=1;
    for(int j=1;j<=e;j++){
     power*=p;
     // If the block ends at i mod power, how many multiples does it contain?
     int quota=(k+power-1-i%power)/power;
     if(quota!=k/power)break;
     opts.push_back(power);
    }
    if(opts.size()==1)continue;
    if(opts.size()==2 && p*p>k && table.size()<W){
     int size=table.size();
     for(int j=0;j<size;j++)table.push_back(mul(table[j],p));
    }else digits.push_back(opts);
   }
   auto emit=[&](num x,num y){
    if(x<=unsigned(2*k) && y<=unsigned(2*k) && x*y<unsigned(2*k-i))return;
    for(int q:qs){
     int rem=(uint64_t(x%q)*uint64_t(y%q)+i)%q;
     int borrow=(k+q-1-rem)/q-k/q;
     if(borrow)return;
    }
    cout<<"case "<<k<<" "<<i<<" "<<rep(x)<<" "<<rep(y)<<"\n";
   };
   bool fast=table.size()==W && mods.size()==9;
   if(fast){
    for(int r=0;r<9;r++){
     int q=mods[r];
     vector<int> v;
     for(auto y:table)v.push_back(y%q);
     for(int x=0;x<q;x++){
      Bits &b=masks[r][x];
      for(int j=0;j<W;j++){
       int z=(x*v[j]+i+q-k%q)%q;
       b[j]=(z<q-k%q);
      }
     }
    }
   }
   auto rec=[&](auto &self,size_t depth,num x)->void{
    if(depth!=digits.size()){
     for(auto y:digits[depth])self(self,depth+1,mul(x,y));
     return;
    }
    counted+=table.size();
    if(!fast){
     for(auto y:table)emit(x,y);
     return;
    }
    const Bits* ptr[9];
    for(int a=0;a<9;a++)ptr[a]=&masks[a][x%mods[a]];
    Bits z=*ptr[0] & *ptr[1] & *ptr[2] & *ptr[3] & *ptr[4] &
      *ptr[5] & *ptr[6] & *ptr[7] & *ptr[8];
    for(size_t j=z._Find_first();j<W;j=z._Find_next(j))emit(x,table[j]);
   };
   rec(rec,0,1);
  }
  cout<<"count "<<k<<" "<<rep(counted)<<endl;
 }
}
