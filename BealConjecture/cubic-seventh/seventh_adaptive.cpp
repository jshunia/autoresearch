#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
U pw(U a,int k,U m){U b=1;while(k){if(k&1)b=b*a%m;a=a*a%m;k>>=1;}return b;}
U inv(U a,U m){for(U b=1;b<m;++b)if(a*b%m==1)return b;assert(false);return 0;}
struct Test {unsigned m;std::vector<uint8_t> good;std::vector<unsigned> reps;double score;};
int main(){
 const std::vector<unsigned> moduli={16,27,49,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421};
 int p,k; U Z;
 while(std::cin>>p>>Z>>k){
 assert(k>=0&&k<63);const U B=U(1)<<k;
 for(int s:{-1,1}){
   std::vector<Test> a;
   for(unsigned m:moduli){
     Test t{m,std::vector<uint8_t>(m),{},0};
     unsigned q=(m==16?2:m==27?3:m==49?7:m);
     std::vector<uint8_t> cube(m);
     for(unsigned j=0;j<m;++j)if(Z%q||j%q)cube[pw(j,3,m)]=1;
     U R=pw(Z%m,p,m);if(s<0)R=(m-R)%m;
     for(unsigned y=0;y<m;++y)if((Z%q||y%q)&&cube[(R+m-pw(y,7,m))%m]){
        t.good[y]=1;t.reps.push_back(y);
     }
     t.score=t.reps.empty()?1e9:std::log(double(m)/t.reps.size())/(0.2+std::log(t.reps.size()));
     if(t.reps.size()<m)a.push_back(std::move(t));
   }
   std::stable_sort(a.begin(),a.end(),[](const Test&A,const Test&B){return A.score>B.score;});
   U M=1,visits=0,hits=0;std::vector<U> res{0};
   size_t j=0;for(;j<a.size();++j){
     const auto& t=a[j]; unsigned m=t.m;
     if(res.empty()||M>=B)break;
     if(t.reps.empty()){res.clear();++j;break;}
     // Bound cost, rather than changing which congruences are tested.
     if(res.size()*t.reps.size()>12000000||M>UINT64_MAX/m)break;
     U h=inv(M%m,m);std::vector<U> next;
     for(U r:res)for(unsigned w:t.reps){U c=r+M*((w+m-r%m)*h%m);if(c<B)next.push_back(c);}
     M*=m;res.swap(next);
   }
   for(U r:res)for(U y=r;y<B;y+=M){
      if(y<2){if(UINT64_MAX-M<y)break;continue;}
      ++visits; bool ok=true;
      for(size_t i=j;i<a.size();++i)if(!a[i].good[y%a[i].m]){ok=false;break;}
      if(ok){++hits;std::cout<<"candidate "<<p<<" "<<Z<<" "<<s<<" "<<y<<"\n";}
      if(UINT64_MAX-M<y)break;
   }
   std::cout<<"summary "<<p<<" "<<Z<<" "<<s<<" "<<k<<" "<<visits<<" "<<hits<<std::endl;
 }
 }
}
