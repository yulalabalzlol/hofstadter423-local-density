#set page(paper:"a4", margin: (x: 22mm,y:22mm),header: [#text(size:9pt,fill:rgb("#125369"))[ERDŐS 423  /  RESEARCH NOTE  /  V2 RC1] #h(1fr) #text(size:9pt)[23 December 2026]],footer: [#text(size:9pt)[Conditional Lean verification  ·  Gerard Chang] #h(1fr) #context counter(page).display()])
#set text(font:"Libertinus Serif",size:11pt)
#set par(leading:0.63em)
#show heading: set text(fill:rgb("#125369"))
#set document(title: "Restricted differences and the growth of Hofstadter’s consecutive-sum sequence",author:"Gerard Chang")
#v(9mm)
#text(fill:rgb("#125369"),weight:"bold",size:10pt)[RESEARCH NOTE  /  RELEASE CANDIDATE 2.0.0-RC1]
#v(6mm)
#text(size:23pt,weight:"bold")[Restricted differences and the growth of Hofstadter’s consecutive-sum sequence]
#v(5mm)
#text(size:13pt)[Gerard Chang]
#linebreak()
School of Physical and Mathematical Sciences, Nanyang Technological University, Singapore
#v(5mm)
#line(length:100%,stroke:0.8pt+rgb("#125369"))
== Abstract
Let $a_1=1$, $a_2=2$, and for each $n>=3$ choose the least integer larger than $a_(n-1)$ that is a sum of consecutive earlier terms. We give a reduction of the growth bound
$ a_n <= n^(18/13 + epsilon) quad (n >= N_epsilon, space epsilon>0) $
to two uniform moment estimates for convex sequences. The main finite inequality controls the total multiplicity of any prescribed set of differences. Its proof uses weighted rows of a graph and a count of pairs of translated triples. We apply the inequality separately to each index separation in a block of high prefix sums. An elementary rank argument supplies the initial local estimate.

The external estimates follow from Corollary 4.1 and Proposition 4.4 of Cushman, Demeter and Wu, as explained in Sections 3 and 8. The accompanying Lean file proves the reduction and leaves those estimates explicit. The conjecture $a_n/n -> 1$ remains open in this work.

== Comparison and scope
Chang’s earlier local-density argument gives exponent $sqrt(2)$. Davis obtains $(5+sqrt(517))/20$ by a second-moment argument. All exponents allow an arbitrarily small positive loss. The change here is to bound the low multiplicity on each lag directly, retaining the power $5/13$ of the number of shifts. The resulting exponent $18/13$ is approximately $1.384615$, compared with $1.386882$ in Davis’s argument.

#block(fill:rgb("#eff6f6"),inset:10pt,width:100%)[
*Review status.* This draft has not received independent mathematical review. The finite inequality and starting estimate have unconditional Lean proofs. Section 8 identifies the precise hypothesis of the final growth theorem. No claim of priority is made.]
#pagebreak()
== 1. The finite estimate
Let $B$ be a finite set of $m>=1$ integers, $r(t)=#sym.hash { (a,b) in B^2 : a-b=t }$, and
$ T=sum_t r(t)^3, quad U=sum_(s,t) r(s)r(t)r(s-t). $
All sums over integer shifts have finite support. For any set $D$ of at most $J$ shifts, $J>0$, put $M=sum_(t in D) r(t)$. We claim
$ M^13 <= 2^26 m^8 J^5 T^2 U. quad (1) $
There is no convexity requirement for (1). Assume $M>0$. Put $delta=M/(2J)$, $d=M/(8m)$, $P={t in D:r(t)>=delta}$ and $F={t in B-B:r(t)>=delta}$. The directed edges with shifts in $P$ number at least $M/2$. Use all shifts in $F$ for the graph. Put $N(a)={i in B:a-i in F}$ and $G={a in B:|N(a)|>=d}$. Since $F$ is symmetric, at most $2m d$ directed edges touch the complement of $G$. At least $M/4$ directed edges survive. Thus
$ sum_(a,b in G) r(a-b) >= delta M/4. $
For $a in G$ and $i in N(a)$ put $w(a,i)=frac(d,abs(N(a)))$ and put $w=0$ elsewhere. These weights lie in $[0,1]$ and have row sums $d 1_G(a)$. Define
$ h(a,z)=1_B(a-z), quad q(z)=sum_(a in G)h(a,z), quad p(i,z)=sum_(a in B)w(a,i)h(a,z). $
Then $sum_i p(i,z)=d q(z)$ and $sum_z h(a,z)h(b,z)=r(a-b)$. Cauchy–Schwarz in $i$ gives, for $X=sum_(i in B,z) p(i,z)^2$,
$ m X >= d^2 sum_z q(z)^2 >= d^2 delta M/4. quad (2) $
This uses the full set of centres $i in B$, including centres outside $G$.
#pagebreak()
== 2. Bounding the same quadratic sum
Extend the weights by zero beyond $B^2$. Write
$ c(s,t)=sum_(i in B) w(i+s,i)w(i+t,i), quad R(s,t)=r(s-t). $
Expansion of $X$ groups its terms by $s=a-i, t=b-i$ and gives $X=sum_(F^2)c R$. The three inputs for interpolation are
$ sum_(F^2)c^2 <= T, quad delta^2 sum_(F^2)R <= U, quad sum_(F^2)c R^2 <= d T. quad (3) $
*First input.* Replace both weights by membership indicators for $i+s,i+t in B$. Squaring and summing over all shifts counts two triples $(a,b,i),(u,v,j)$ with $a-i=u-j$ and $b-i=v-j$. Equivalently $a-u=b-v=i-j$. For each translation $l$ the count is $r(l)^3$. This includes zero.

*Second input.* Both $r(s)$ and $r(t)$ are at least $delta$ on $F^2$ since $r(-s)=r(s)$. Sum the resulting comparison against $R$.

*Third input.* Regroup by endpoints $a,b$. For each ordered pair the inner sum $sum_i w(a,i)w(b,i)$ is at most $sum_i w(a,i)<=d$. Summing $d r(a-b)^2$ over the ordered pairs gives $d T$.

Hölder applied to $c^2,R,c R^2$ yields
$ X^3 <= (sum c^2)(sum R)(sum c R^2), quad X^3 delta^2 <= T^2 U d. $
The Lean proof uses Cauchy–Schwarz twice after the first split of $X$ into factors with squares $c sqrt(R)$ and $c R^(3/2)$. Cubing (2) and substituting this estimate gives $d^5 delta^5 M^3 <= 64 m^3 T^2 U$. Substitution of $d,delta$ gives (1).

== 3. Convex input
For $B$ in strictly increasing order with strictly increasing consecutive gaps, Cushman, Demeter and Wu (CDW), Proposition 4.4 and Corollary 4.1, give for every $theta>0$
$ T ≪ m^3 log(2m), quad U ≪_theta m^(4+theta). $
Indeed $U$ counts $(a-u)-(b-v)=i-j$, equivalently $a+v+j=u+b+i$, exactly the three-fold sum energy. The singleton case follows directly. We use the two estimates as external results. Hence (1) gives
$ M ≪_epsilon m^(18/13+epsilon) J^(5/13). $
Here the fixed constant and logarithm are absorbed by choosing $theta$ sufficiently small relative to $epsilon$. The exponent on $J$ is essential. Replacing this estimate with a bound only on ordinary energy changes the bootstrap.
#pagebreak()
== 4. An elementary local starting estimate
Write $S_0=0$, $S_j=sum_(i=1)^j a_i$, $A={a_1,a_2,...}$ and $D(x)=|A ∩ [x/2,x]|$. Each positive $S_j-S_i$ lies in $A$. For a singleton this is immediate. Otherwise the sum exceeds $a_j$ and would have been available at the first step passing it. The two preceding terms give $a_(j+1)<=a_j+a_(j-1)$ for $j>=2$, so $a_(j+1)<=2a_j$ for $j>=1$.

*Rank estimate.* For each integer $t>=1$,
$ a_(t^3) <= S_(4t^2). $
Suppose instead that $S_(4t^2)<a_N$ where $N=t^3$, and write $m=2t^2$. For $0<=i<m$ and $0<=j<=m$, define the rank $r_(i j)$ by
$ a_(r_(i j))= S_(m+1+i)-S_j. $
All ranks are below $N$. They decrease strictly along each row. The ordered adjacent pair of ranks determines its location. Indeed subtracting the two associated terms gives $a_(j+1)$, determining $j$, and then the first rank determines $i$. Thus at most $N t$ drops have size below $t$, by recording the first rank and the drop. The sum of all drops is at most $m N$ by telescoping. Charging $t$ to every position gives
$ m^2 t <= m N + N t^2, $
which says $4t^5<=3t^5$. This is impossible.

*Polynomial growth.* For $k^3<n<=(k+1)^3$ choose $m=4(k+1)^2$. For $k>=16^4$, we have $m<=16k^2<n$ and $m^4<=k^9<n^3$. Strong induction, absorbing the initial range into $C$, gives
$ a_n <= S_m <= m a_m <= C m^4 <= C n^3. $

*The local window.* For $x>=S_3$ let $S_n<=x<S_(n+1)$. Then $a_(n+1)<=a_n+a_(n-1)<=6a_(n-2)$. Since $S_n>=a_n+a_(n-1)+a_(n-2)$ we get $7a_(n+1)<=6 S_n$ and $13 S_n>=7x$. Whenever $26 S_k<=x$, the $k+1$ distinct terms $S_n-S_i$, $0<=i<=k$, all lie in $[x/2,x]$. Taking $k=D(x)$ therefore gives
$ x < 26 S_(D(x)) <= 26 C D(x)^4. $
In particular $D(x)$ tends to infinity. For each integer $b>=5$, eventually $log x <= b log D(x)$. This whole starting argument uses no external estimate.
#pagebreak()
== 5. Choosing high endpoints by a suffix
Denote by $P(p)$ the assertion $log x <= p log D(x)$ for all sufficiently large positive integers $x$. Assume $P(p)$, $18/13+1000 eta<=p<=13$ and $eta>0$. Since $D(a_m)<=m$, for large $m$ we have $a_m<=m^p$ and $S_m<=m^(p+1)$. The inequality $2 S_m>=a_m D(a_m)$ also gives
$ (p+1)log a_m <= p(log S_m + log 2). $
Let $S_n<=x<S_(n+1)$, with $x$ large. Set $Z=log x$. The index $n$ tends to infinity. Thus $16a_n<=x$ eventually, and $a_(n+1)<=x/8$. It follows that $S_n>=7x/8$. Choose $b$ with $S_b<3x/4<=S_(b+1)$. The $k=n-b$ steps ending at $S_(b+1),...,S_n$ have total length at least $x/8$.

*Suffix lemma.* A list of $k>=1$ positive steps has a suffix of length $J$ and first step $L$ satisfying
$ "sum of all steps" <= (1+log k) J L. $
To see this, maximize the product of suffix length and first step. The step with $h$ steps remaining including itself is at most $J L/h$. Sum over $h$ and use $sum_(h=1)^k 1/h <=1+log k$. The formal proof implements the same estimate by induction, using $1/h <= log h - log(h-1)$ for $h>=2$.

Apply the lemma with the steps above. The selected endpoints form $H={S_(u+1),...,S_(u+J)}$ with $u+J=n$, $L=a_(u+1)$. They lie in $[3x/4,x]$. Since steps are increasing and $k<=x$,
$ x/(8(1+Z)) <= J L <= x. $
Put $j=log J$, $t=log L$, $R=log 8+log(1+Z)$. Then $Z-R<=j+t<=Z$, and
$ (p+1) j >= Z - (p+1)R - p log 2 $
by the upper estimate on $a_n$. For fixed $eta$ and large $x$ both losses are at most $eta Z$. In Lean, apply $log y<=y-1$ to $y=(eta/100)(1+Z)$ and absorb constants into $(eta/100)Z$. We have therefore constructed the two numerical lower bounds required for the bootstrap, without any unproved selection hypothesis.
#pagebreak()
== 6. Choosing the low block and counting collisions
Write $Z=log x$, $j=log J$, $t=log L$, $E=eta Z$ and $b=13p+18$. Eventually $(p+1)j>=Z-E$ and $t+j>=Z-E$. Choose
$ m=floor(exp((13t+8j-14E)/b)), quad B={S_0,...,S_(m-1)}. $
Since $eta<0.012$, $13t+8j>=8(Z-E)$, so $m$ tends to infinity. Rounding costs at most $b log 2<= E$ eventually. Thus
$ 13t+8j-15E <= b log m <= 13t+8j-14E. $
With $V=S_m<=m^(p+1)$ we have $V=o(x)$ since $b>13(p+1)$ and $13t+8j<=13Z$. In particular $V<=x/4$. All $H-B$ values are terms in $[x/2,x]$. Put $K=floor(V/L)$. If $K>0$, $log K <= (p+1)log m - t + E$ eventually. From Section 3,
$ 26 log 2+2 log T+log U <= 10 log m + E $
eventually, by choosing the two moment losses $theta=eta/4$, absorbing $26 log 2$ into $theta log m$, and using $m<=x$. Thresholds may depend on $p,eta$.

For each $1<=k<=K$ the differences between endpoints of $H$ at index distance $k$ form a set $D_k$ of at most $J$ distinct shifts, since each successive such difference increases strictly. Empty lags are allowed. Write $M_k=sum_(u in D_k)r(u)$. For $K>0$ and $M_k>0$, taking logarithms in (1) yields
$ 13 log(K M_k/(J m)) <= b log m - 13 t - 8j + 14 E <= 0. $
Thus $K M_k <= J m$, also valid if $M_k=0$. If $K=0$ the off-diagonal sum is empty. For the frequencies $f$ of $H-B$, matching two differences yields the bound below
$ sum f^2 <= J m+2 sum_(k=1)^K M_k <= 3J m. $
Larger lags are impossible because they give shifts exceeding $V$. Each forward collision is determined by its lag and ordered pair of low indices, by strict increase of the high shifts. Cauchy–Schwarz gives $3 D(x)>=J m$.

== 7. Iteration
As $log 3<=E$ eventually, the lower scale bound gives
$ b log D(x) >= (b+8)j +13t - (15+b)E $
and substituting $t>=Z-E-j$ and $(p+1)j>=Z-E$ yields $b log D(x)>=(26-228 eta)Z$. For $18/13+1000 eta<=p<=13$, one has $(p-eta)(26-228 eta)>=b$. Thus $P(p-eta)$ follows. Take $eta=epsilon/1000$ and iterate from 13 until $p<=18/13+epsilon$. Finally use $D(a_n)<=n$.
#pagebreak()
== 8. What the compiler checks
The file `Hofstadter423_v2.lean` uses Lean 4.24.0 and Mathlib v4.24.0. All declarations below belong to `Hof423`. The compiler checks existence and uniqueness via `hof_greedy` and `Greedy.unique`. The specialized result is `hof_growth`.

#block(fill:rgb("#eff6f6"),inset:10pt,width:100%)[
For every function $a: NN -> NN$ satisfying `Greedy a`, assuming `ConvexMoments`, for every $epsilon>0$ there exists $N$ such that for every $n>=N$, $a_n <= n^(18/13+epsilon)$.]

#table(columns:(35%,65%),inset:6pt,stroke:0.5pt+rgb("#b4c6ca"),
[*Lean declaration*],[*Checked scope*],
[`restrictedMoment`],[(1) for finite integer coordinates. No external moments are assumed here.],
[`cubeEq`, `sixEq`],[Difference multiplicities and the exact count of equal three-term sums.],
[`Greedy.localFourth`],[The unconditional local estimate of Section 4.],
[`Greedy.highBlocks`, `chooseSize`],[Suffix selection, rounding and admissible low scale.],
[`forwardCount`, `Greedy.finiteOfPrefix`],[Injection of positive collisions into lag-indexed low pairs and the complete finite count.],
[`Greedy.growthOfMoments`],[Combines the above with exponent descent from 13 and passage to $a_n$.])

*External input.* For each $theta>0$ there must be a common threshold beyond which every strictly increasing, strictly convex integer sequence restricted to its first $m$ points satisfies $T<=m^(3+theta)$ and $U<=m^(4+theta)$. These follow on paper from CDW by applying Corollary 4.1 with $theta/2$ and Proposition 4.4, absorbing constants and logarithms. The formalization leaves these bounds as an explicit hypothesis. Its axiom report cannot discharge that hypothesis. Density one remains open in this work. No priority claim is made.

#pagebreak()
== References and contributions
- A. Cushman, C. Demeter and S. Wu. #link("https://arxiv.org/pdf/2608.12316v3")[Near optimal three-fold additive energy bound for points on convex curves], v3, Corollary 4.1 and Proposition 4.4.
- Cinna Davis with Codex. #link("https://itsdavis.com/solved-conjectures/results/erdos-423-hofstadter/growth/")[A local growth bound for Hofstadter’s sequence]. The local bootstrap adapts that argument, with an elementary starter and a suffix selection. The proposed change is the restricted estimate (1) used separately at each lag.
- Gerard Chang. #link("https://aixiv.online/abs/2612.06504")[A Local-Density Bootstrap for the Hofstadter Consecutive-Sum Sequence]. Earlier project draft.
- Quanyu Tang. #link("https://arxiv.org/abs/2603.09939v3")[The Hofstadter Consecutive-Sum Sequence Omits Infinitely Many Positive Integers], v3. Background on closure and omissions.


== Authorship and disclosure
Gerard Chang directed the research. ChatGPT and Codex provided substantial assistance with mathematical derivations, alternative arguments, manuscript drafting, formalization and computational checks. This is an AI-derived research draft. The affiliation identifies the author and implies no institutional endorsement.

== Reviewer checklist
+ Verify the convention for positive and signed differences. The low-block inequality uses all signed differences, including zero, while the positive lags in Section 6 use only positive shifts.
+ Check uniformity in the two convex moment estimates. The threshold after absorbing constants must depend only on the loss, independently of the prefix under consideration.
+ Compare the six ordered indices in `tripleEnergy` with the definition of the three-fold sum energy in the cited preprint.
+ Reproduce the Lean checks using the accompanying scripts. Review the declaration of `ConvexMoments` together with the assumptions of `hof_growth`. An axiom audit alone cannot reveal the mathematical strength of a theorem’s arguments.

== Reproducibility
The package includes the complete Lean source, a signature test, an axiom audit, exact arithmetic checks and compiler output. See the README for commands and the verification notes for the mapping from mathematical claims to declarations. The numerical tests check finite instances only.
