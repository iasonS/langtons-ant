// final104/dfs/dfs.c -- third method, no SAT, no shift list, no record normal form.
// Depth-first search over turn words, straight from the definition of a highway:
//   - start heading up at (0,0); first turn is R (every highway has an R turn somewhere: all-L is a closed loop);
//   - at the first visit of a cell inside the window its colour is unknown -> branch over all n colours;
//   - at a later visit inside the window the colour is the previous one + 1 (no visit from another period can fall
//     between two visits of the same window);
//   - at every even depth r with heading up and position s != 0, the prefix is tested as a highway of period r by the
//     literal rule: colour at step i = (visits to that cell at earlier steps of the window
//                                       + visits of the window to cell + j*s, j = 1,2,...) mod n  must equal the
//     colour assumed in the search.
// Every highway of period <= PMAX is reported (once per phase that starts with an R turn).
// usage: dfs RULE PMAX [NSHARD SHARD [SPLITDEPTH]]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 256
#define B 120
#define IDX(x,y) (((y)+N/2)*N+((x)+N/2))
static const int DX[4]={0,1,0,-1}, DY[4]={-1,0,1,0};
static unsigned char last[N*N], F[N*N], tmp[N*N];
static char w[512]; static unsigned char col[512]; static int px[513], py[513];
static const char *rule; static int n, PMAX, NSH=1, SH=0, SPLIT=14;
static unsigned long long nodes=0, tested=0, found=0, splitc=0, bydepth[513];
static int check(int P,int sx,int sy){
  int r, ok=1;
  for(r=0;r<P;r++){
    int x=px[r], y=py[r]; int c=tmp[IDX(x,y)];
    int xx=x+sx, yy=y+sy;
    while(xx>=-B&&xx<=B&&yy>=-B&&yy<=B){ c+=F[IDX(xx,yy)]; xx+=sx; yy+=sy; }
    if(c%n!=col[r]){ ok=0; break; }
    tmp[IDX(x,y)]++;
  }
  for(int i=0;i<r;i++) tmp[IDX(px[i],py[i])]=0;
  return ok;
}
static void rec(int r,int x,int y,int h){
  nodes++; bydepth[r]++;
  if(r==SPLIT){ if((splitc++ % NSH)!=(unsigned long long)SH) return; }
  if(r>0 && !(r&1) && h==0 && (x||y)){
    tested++;
    if(check(r,x,y)){ found++; printf("FOUND rule=%s P=%d shift=(%d,%d) word=%.*s\n",rule,r,x,y,r,w); fflush(stdout); }
  }
  if(r==PMAX) return;
  int i=IDX(x,y); unsigned char old=last[i];
  int c0 = old? (old%n) : 0, c1 = old? c0 : n-1;       // old = previous colour + 1  -> next colour = old % n
  for(int c=c0;c<=c1;c++){
    char t=rule[c];
    if(r==0 && t!='R') continue;
    int h2=(h+(t=='R'?1:3))&3;
    last[i]=c+1; F[i]++; w[r]=t; col[r]=c; px[r+1]=x+DX[h2]; py[r+1]=y+DY[h2];
    rec(r+1,px[r+1],py[r+1],h2);
    F[i]--;
  }
  last[i]=old;
}
int main(int argc,char**argv){
  rule=argv[1]; n=strlen(rule); PMAX=atoi(argv[2]);
  if(argc>4){ NSH=atoi(argv[3]); SH=atoi(argv[4]); } if(argc>5) SPLIT=atoi(argv[5]);
  if(PMAX/2+1>=B||PMAX>500) return 2;
  px[0]=py[0]=0; rec(0,0,0,0);
  printf("DONE rule=%s PMAX=%d nshard=%d shard=%d split=%d nodes=%llu tested=%llu found=%llu\n",rule,PMAX,NSH,SH,SPLIT,nodes,tested,found);
  if(getenv("DEPTHS")) for(int d=2;d<=PMAX;d+=2) fprintf(stderr,"%d %llu\n",d,bydepth[d]);
  return 0;
}
