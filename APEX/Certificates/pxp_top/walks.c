#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int m=atoi(argv[1]);
  int nc=0; int *cfg=malloc(sizeof(int)*(1<<m)); int *id=malloc(sizeof(int)*(1<<m));
  for(int s=0;s<(1<<m);s++){ id[s]=-1; if((s&(s>>1))==0){id[s]=nc;cfg[nc++]=s;} }
  long p3[32]; p3[0]=1; for(int i=1;i<=m;i++)p3[i]=p3[i-1]*3;
  long N=(long)nc*p3[m];
  u128 *a=calloc(N,sizeof(u128)), *b=calloc(N,sizeof(u128));
  if(!a||!b){printf("oom\n");return 1;}
  for(int c=0;c<nc;c++) a[(long)c*p3[m]+0]=1;
  for(int step=0;step<2*m;step++){
    memset(b,0,N*sizeof(u128));
    for(int c=0;c<nc;c++){ int s=cfg[c];
      for(long v=0;v<p3[m];v++){ u128 x=a[(long)c*p3[m]+v]; if(!x)continue;
        for(int j=0;j<m;j++){ int cj=(v/p3[j])%3; if(cj==2)continue;
          int t=s^(1<<j); if(id[t]<0)continue;
          b[(long)id[t]*p3[m]+v+p3[j]]+=x; } } }
    u128*tmp=a;a=b;b=tmp; }
  u128 tot=0; long full=p3[m]-1; /* all counts 2: sum 2*3^j = 3^m-1 */
  for(int c=0;c<nc;c++) tot+=a[(long)c*p3[m]+full];
  char buf[64]; int L=0; if(tot==0){buf[L++]='0';} while(tot){buf[L++]='0'+(int)(tot%10);tot/=10;}
  printf("%d ",m); for(int i=L-1;i>=0;i--)putchar(buf[i]); printf("\n"); return 0; }
