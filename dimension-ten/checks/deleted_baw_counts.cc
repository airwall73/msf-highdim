#include <cstdio>
#include <array>
using namespace std;
array<int,10> w[7],v1{},v2{},e{};
long int yes1[7]{},yes2[7]{},no1[7]{},no2[7]{};
void walk(int n,bool hit){
 auto x=w[n];
 if(x==v1)(hit?yes1:no1)[n]++;
 if(x==v2)(hit?yes2:no2)[n]++;
 if(n==6)return;
 for(int j=0;j<10;j++)for(int s:{-1,1}){
 x[j]+=s;bool rep=false;for(int k=0;k<n;k++)if((w[n]==w[k] && x==w[k+1]) || (w[n]==w[k+1] && x==w[k]))rep=true;
 if(!rep){w[n+1]=x;walk(n+1,hit||x==e);}x[j]-=s;
 }
}
int main(){e[0]=1;v1[0]=1;v1[1]=1;v2[0]=2;walk(0,false);for(int t=2;t<=6;t+=2)printf("%d diag: kept %ld removed %ld   straight kept %ld removed %ld\n",t,no1[t],yes1[t],no2[t],yes2[t]);}
