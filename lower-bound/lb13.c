/* Exhaustive check of the White strategy of Proposition (N >= 13).
 * Black's first four stones b1..b4 range over all legal choices (b1 up to symmetry,
 * 36 representatives); White's stones at plies 2,4,6,8 follow the strategy of the
 * paper. After ply 8 we decide EXACTLY whether Black can complete a window by ply 11
 * (Black to move with plies 9, 10, 11 left):
 *   win  <=>  FP_B != {}  or  exists empty m: FP_W(P)\{m} = {} and |FP_B(P+m)| >= 2.
 * The program also checks every claim the strategy relies on (legal moves, Claim B). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 15
static int nwin, wcell[600][5], wdir[600], cellwin[225][20], ncw[225];
static const int DR[4]={0,1,1,1}, DC[4]={1,0,1,-1};
static int on(int r,int c){return r>=0&&r<N&&c>=0&&c<N;}
static void init(void){
  for(int d=0;d<4;d++)for(int r=0;r<N;r++)for(int c=0;c<N;c++){
    if(!on(r+4*DR[d],c+4*DC[d]))continue;
    for(int k=0;k<5;k++){int x=(r+k*DR[d])*N+c+k*DC[d];wcell[nwin][k]=x;cellwin[x][ncw[x]++]=nwin;}
    wdir[nwin++]=d;}
}
static __thread long long cnt_pos, cnt_win, cnt_bad;
static int weak=0; /* control: 1 = White plays arbitrary stones at plies 4,6,8; 2 = only ply 6 arbitrary */
typedef struct { signed char col[225]; int b[4], nb; } B; /* col: 0 empty, 1 black, 2 white */
static int any_empty(B*s){static const int pref[4]={210,0,14,224};
  for(int i=0;i<4;i++)if(!s->col[pref[i]])return pref[i];
  for(int x=0;x<225;x++)if(!s->col[x])return x; return -1;}
static int cellat(int x,int dr,int dc,int k){int r=x/N+k*dr,c=x%N+k*dc;return on(r,c)?r*N+c:-1;}
static int whiteoff(B*s,int x){return x<0||s->col[x]==2;}
/* geometry of b1,b2 */
static __thread int g_coll,g_adj,g_dr,g_dc,g_k; /* per thread: geom() is called inside the parallel loop */
static void geom(int b1,int b2){int dr=b2/N-b1/N,dc=b2%N-b1%N,adr=abs(dr),adc=abs(dc);
  g_coll=(dr==0||dc==0||adr==adc); g_dr=(dr>0)-(dr<0); g_dc=(dc>0)-(dc<0); g_k=adr>adc?adr:adc; g_adj=g_coll&&g_k==1;}
static int place(B*s,int x){ if(x<0||s->col[x]){cnt_bad++;return 0;} s->col[x]=2; return 1;}
static int ply4(B*s){ if(weak==1) return any_empty(s); int b1=s->b[0],b2=s->b[1]; geom(b1,b2);
  if(!g_coll) return any_empty(s);
  if(!g_adj){ for(int k=1;k<g_k;k++){int x=cellat(b1,g_dr,g_dc,k); if(s->col[x]==2) return any_empty(s);} return cellat(b1,g_dr,g_dc,1);}
  int p2=cellat(b2,g_dr,g_dc,1);
  int ii = whiteoff(s,cellat(b1,g_dr,g_dc,-1))||whiteoff(s,cellat(b1,g_dr,g_dc,-2))||whiteoff(s,cellat(b1,g_dr,g_dc,-3));
  if(!whiteoff(s,p2)) return p2;
  if(!ii) return cellat(b1,g_dr,g_dc,-1);
  return any_empty(s);}
static int ply6(B*s){ if(weak) return any_empty(s); int b1=s->b[0],b2=s->b[1]; geom(b1,b2);
  if(!g_adj) return any_empty(s);
  int ii=0; for(int k=1;k<=3;k++) if(whiteoff(s,cellat(b1,g_dr,g_dc,-k))) ii=1;
  if(ii) return any_empty(s);
  for(int k=1;k<=3;k++){int x=cellat(b1,g_dr,g_dc,-k); if(!s->col[x]) return x;}
  cnt_bad++; return -1;}
/* windows containing b1 or b2, deduplicated */
static int cand(B*s,int*out){int n=0; for(int j=0;j<2;j++){int x=s->b[j]; for(int i=0;i<ncw[x];i++){int w=cellwin[x][i],dup=0; for(int t=0;t<n;t++)if(out[t]==w)dup=1; if(!dup)out[n++]=w;}} return n;}
static int ply8(B*s){ if(weak==1) return any_empty(s); int ws[64],n=cand(s,ws),T[64],nt=0,mask0=-1;
  for(int i=0;i<n;i++){int w=ws[i],nbk=0,nwh=0,mask=0; for(int k=0;k<5;k++){int x=wcell[w][k]; if(s->col[x]==2)nwh++; for(int j=0;j<4;j++)if(s->b[j]==x){nbk++;mask|=1<<j;}}
    if(nwh==0&&nbk>=3){ if(nbk!=3)cnt_bad++; if(mask0<0)mask0=mask; else if(mask!=mask0)cnt_bad++; T[nt++]=w; }}
  if(!nt) return any_empty(s);
  int w=T[0],d=wdir[w],x=-1,z=-1,ix=0,iz=0;
  for(int k=0;k<5;k++)if(s->col[wcell[w][k]]==1){if(x<0){x=wcell[w][k];ix=k;} z=wcell[w][k];iz=k;}
  if(iz-ix>=3){ for(int k=ix;k<=iz;k++) if(!s->col[wcell[w][k]]) return wcell[w][k]; cnt_bad++; return -1; }
  int z1=cellat(z,DR[d],DC[d],1),hit=0;
  for(int t=0;t<nt;t++)for(int k=0;k<5;k++)if(wcell[T[t]][k]==z1)hit=1;
  if(hit) return z1;
  return cellat(x,DR[d],DC[d],-1);}
/* exact: can Black complete a window within plies 9..11? */
static int blackwins(B*s){int ws[64],n=cand(s,ws),pu[64],pv[64],np=0;
  for(int i=0;i<n;i++){int w=ws[i],nbk=0,nwh=0,e[5],ne=0; for(int k=0;k<5;k++){int x=wcell[w][k]; if(s->col[x]==1)nbk++; else if(s->col[x]==2)nwh++; else e[ne++]=x;}
    if(nwh)continue; if(nbk==4) return 1; if(nbk==3){pu[np]=e[0];pv[np]=e[1];np++;}}
  /* White five points: a window with 4 white stones and one empty point */
  int fw[8],nfw=0,w2=-1; for(int x=0;x<225;x++)if(s->col[x]==2){w2=x;break;}
  for(int i=0;i<ncw[w2];i++){int w=cellwin[w2][i],nwh=0,nbk=0,e=-1; for(int k=0;k<5;k++){int x=wcell[w][k]; if(s->col[x]==2)nwh++; else if(s->col[x]==1)nbk++; else e=x;} if(nwh==4&&!nbk)fw[nfw++]=e;}
  for(int i=0;i<np;i++)for(int side=0;side<2;side++){int m=side?pv[i]:pu[i],partner=side?pu[i]:pv[i],ok=1;
    for(int t=0;t<nfw;t++)if(fw[t]!=m)ok=0; if(!ok)continue;
    for(int j=0;j<np;j++){int q=-1; if(pu[j]==m)q=pv[j]; else if(pv[j]==m)q=pu[j]; if(q>=0&&q!=partner) return 1;}}
  return 0;}

/* brute force BW(P,3) by definition, for cross-checking blackwins() on samples */
static int fivept(B*s,int col){for(int w=0;w<nwin;w++){int a=0,e=0;for(int k=0;k<5;k++){int c=s->col[wcell[w][k]];if(c==col)a++;else if(!c)e++;}if(a==4&&e==1)return 1;}return 0;}
static int brute(B*s){ if(fivept(s,1)) return 1;
  for(int m=0;m<225;m++){ if(s->col[m])continue; s->col[m]=1; int ok=!fivept(s,2);
    for(int w=0;ok&&w<225;w++){ if(s->col[w])continue; s->col[w]=2; if(!fivept(s,1))ok=0; s->col[w]=0; }
    s->col[m]=0; if(ok) return 1; }
  return 0;}
static __thread long long nbrute, nmis, nbwin;

int main(int argc,char**argv){ if(argc>1) weak=atoi(argv[1]); int only=argc>2?atoi(argv[2]):-1; init(); if(nwin!=572){printf("nwin %d\n",nwin);return 2;}
  int reps[36],nr=0; for(int r=0;r<8;r++)for(int c=r;c<8;c++)reps[nr++]=r*N+c;
  long long P=0,W=0,BAD=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:P,W,BAD)
  for(int ri=0;ri<36;ri++){ if(only>=0&&ri!=only) continue; B s; memset(&s,0,sizeof s); cnt_pos=cnt_win=cnt_bad=0; nbrute=nmis=nbwin=0;
    long long lp=0,lw=0,lb=0;
    s.b[0]=reps[ri]; s.col[s.b[0]]=1; int w2=any_empty(&s); s.col[w2]=2;
    for(int b2=0;b2<225;b2++){ if(s.col[b2])continue; s.col[b2]=1; s.b[1]=b2;
      cnt_bad=0; int w4=ply4(&s); if(!place(&s,w4)){lb++; s.col[b2]=0; continue;}
      for(int b3=0;b3<225;b3++){ if(s.col[b3])continue; s.col[b3]=1; s.b[2]=b3;
        cnt_bad=0; int w6=ply6(&s); lb+=cnt_bad; if(!place(&s,w6)){lb++; s.col[b3]=0; continue;}
        for(int b4=0;b4<225;b4++){ if(s.col[b4])continue; s.col[b4]=1; s.b[3]=b4;
          cnt_bad=0; int w8=ply8(&s); lb+=cnt_bad; cnt_bad=0;
          if(place(&s,w8)){ lp++; int f=blackwins(&s); if(f) lw++; if(lp%40009==0 || (f && nbwin<60)){ int g=brute(&s); nbrute++; nbwin+=g; if(f!=g) nmis++; } s.col[w8]=0; } else lb++;
          s.col[b4]=0; }
        s.col[w6]=0; s.col[b3]=0; }
      s.col[w4]=0; s.col[b2]=0; }
    fprintf(stderr,"b1=%c%d positions=%lld blackwins=%lld bad=%lld brute-checked=%lld (wins %lld) mismatches=%lld\n","ABCDEFGHIJKLMNO"[reps[ri]%N],15-reps[ri]/N,lp,lw,lb,nbrute,nbwin,nmis); BAD+=nmis;
    P+=lp; W+=lw; BAD+=lb; }
  printf("positions after ply 8: %lld\nBlack wins by ply 11: %lld\nstrategy violations: %lld\n",P,W,BAD);
  return (W||BAD)?1:0;}
