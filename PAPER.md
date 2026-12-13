# Rainbow quota thresholds on loose chains of triangles

**QingCaiA** · 13 December 2026 · Research and formalization with OpenAI Codex

**Abstract.** We study complete graphs with a prescribed number of edges of each colour. For a chain of $m$ triangles with consecutive triangles meeting in one vertex, we construct a realization avoiding a rainbow chain whenever $m\ge 2r$ and the order is at least $(16r+10)k^{1+1/(2r+1)}$. Here $k$ counts labels and $r\ge 2$ is arbitrary. The same realization works for every length above the cutoff. We prove matching lower bounds at seven and eight triangles. These give orders $k^{8/7}$ and $k^{10/9}$, respectively.

![An eight-triangle chain with its seven junctions](chain.svg)

## 1. Statement

Let $T_m$ have vertices $0,\ldots,2m$ and all three edges on $2i,2i+1,2i+2$ for $0\le i<m$. A rainbow copy uses distinct vertices and different colours on **all** target edges. Additional host edges between its vertices are allowed. For $m\ge 1$ the degeneracy is two. The largest label in any nonempty subset has at most two neighbours in it, while the first three labels form a triangle.

Use Wu and Yan's Definition 1.3 [1]. For a fixed graph $H$ and positive integer $k$, let $g(H,k)$ be the least starting order $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative integers summing to $n(n-1)/2$, there is a colouring of the edges of $K_n$ with these exact counts and no rainbow $H$. Use infinity if no start exists. The formalization takes starting orders in the natural numbers, including zero.

**Theorem A.** For $r\ge 2$, $m\ge 2r$ and $k\ge 1$,

$$
g(T_m,k)\le (16r+11) k^{1+1/(2r+1)}.
$$

This comes from the simultaneous construction in the abstract. The surplus exponent $1/(2r+1)$ tends to zero. One first chooses a finite graph and then lets $k$ increase.

<!-- page -->

## 2. Two critical lengths

**Theorem B.** Write $P=8\cdot 10^{20}$. For every sufficiently large integer $k$,

$$
k^{8/7}/(2P)^8 < g(T_7,k) \le 59k^{8/7},
$$

$$
k^{10/9}/(2P)^{10} < g(T_8,k) \le 75k^{10/9}.
$$

The constants leave room for elementary inequalities. They are not optimized. The lower bounds use four disjoint groups of labels. The vector is realizable even before we ask what graph it forces.

**Consequences.** The six-triangle result [3] supplies the other member of the pair with exponent $8/7$. At eight the order drops. For each fixed $M\ge 0$, eventually

$$
Mk < g(T_8,k),\qquad M g(T_8,k) < g(T_7,k).
$$

The second inequality continues to hold with any $m\ge 8$ on the left. Moreover $M g(T_m,k)<g(T_8,k)$ simultaneously for all $m\ge 10$. These comparisons follow from Theorems A and B since any positive power of $k$ eventually exceeds a fixed constant. The new upper bounds include $75k^{10/9}$ at nine and $91k^{12/11}$ at ten and eleven.

**Context.** Wu and Yan [1] obtained general bounds between linear and $k^{3/2}/\sqrt{\ln k}$ for graphs of degeneracy two. Earlier chain results [2,3] determine the orders at four and five triangles as $k^{6/5}$ and at six as $k^{8/7}$. The common upper bound in [3] ceases to improve after six. Here the number of times the argument removes the outer two junctions is a parameter.

**Structure of the proof.** Sections 3 and 4 prove Theorem A. Sections 5 through 9 develop the tools for Theorem B. Sections 10 and 11 handle different obstructions at the two lengths. Section 12 realizes the required vectors and verifies the quantifiers. The proof uses the finite counting arguments of [2,3], which we detail to make clear where their constants and hypotheses enter.

<!-- page -->

## 3. The inner edges a chain can use

Fix $r\ge 2$. Take nondecreasing positive integer widths $w_0,\ldots,w_{2r}$ starting at one. Equal successive widths are permitted. Write

$$
u=w_{2r},\qquad v=w_{r+2},\qquad s=w_{r+1}.
$$

Order the first $u$ vertices, called the hubs. Inside the first $v$, colour every edge meeting the first $s$ vertices with one colour $j$. On the other $v-s$ vertices use successive monochromatic stars. For each remaining hub $y$, use one mark $q_y$ on all edges to earlier hubs. No rainbow triangle lies among the hubs. A triangle in the first $v$ either meets the first $s$ or has a last vertex with two equal spokes. The same last-vertex test applies to later hubs.

Add all outside vertices one by one. Each new vertex $x$ uses a mark $p_x$ to a prefix of hubs of some allowed width, and one colour on all its remaining edges to earlier vertices. The widths are nonincreasing in insertion order. All marks and ordinary colours may be reused.

**Outside vertices.** In a rainbow triangle the last outside vertex must meet exactly one earlier vertex in its prefix, so it spends its mark. If another outside vertex occurs, it too spends its mark on the same hub by nesting. Thus every outside vertex in a rainbow triangle spends its own mark on an incident edge. A junction shared by consecutive triangles of a rainbow copy cannot spend that colour twice. All junctions are hubs.

**Inside vertices.** A hub edge used by a rainbow triangle crosses one of the allowed cuts. If both ends lie in the first $v$, that cut has width at most $s$, so the edge costs $j$. In a prefix of width $w_{i+1}$ with $i\ge r+2$, consider an endpoint $y$ outside the first $w_i$. Any such crossing edge at $y$ within the prefix must lead to an earlier hub. There is no allowed width strictly between $w_i$ and $w_{i+1}$. The edge therefore costs $q_y$. This rule is required only on edges belonging to rainbow triangles.

<!-- page -->

## 4. Trimming and exact payment

Index the junctions by $1,\ldots,m-1$. After $b$ trims, every junction from $b+1$ to $m-1-b$ lies in the first $w_{2r-b}$ hubs. This holds initially. Until $b=r-2$, an interior junction outside the next prefix would pay the same mark on its two distinct edges to neighbouring junctions. This proves the induction. If $m\ge 2r$, the three junctions $r-1,r,r+1$ now lie among the first $v$. Their two successive edges repeat $j$.

![Each trim removes the endpoints of the junction interval](trim.svg)

In the diagram $r=4$ and $m=8$. The labels within the circles are junction indices. The two surviving edges both cost $j$.

Write $e(n)=n(n-1)/2$. Choose $x=k^{1/(2r+1)}$, $R=\lceil x\rceil$, $w_i=\lceil x^i\rceil$ and $N=4kR$. Then $w_{i+1}\le Rw_i$, $w_{2r+1}=k$, $u\le k$, $k\le Ru$ and $sv\le 4x^{2r+3}\le 4kR^2$. Suppose $n\ge (16r+10)kx$. Since $R\le 2x$, we have $n\ge (8r+5)kR$. Use $X=n-u-2rN\ge N$ rows of width $u$, then $N$ of each width $w_{2r-1},\ldots,w_0$. Charge $J=e(s)+s(v-s)\le sv$ to $j$ first. Some label covers it since $e(n)>kJ$.

Pay the nonprefix parts of outside rows in reverse order. Leave all prefix payments outstanding. With $y$ previous outside vertices and width $t$, the cost is $u+y-t$. In a later batch $y\ge X\ge 4k$, and the outstanding total is at least $e(y+1)+(y+1)u>k(u+y-t)$. In the first batch it is at least $e(y+1)+Xu>ky$, using $Xu\ge k^2$ and $2ky\le k^2+y^2$.

<!-- page -->

## 4.1. Absorbing every remaining balance

A collection of indivisible payments of total size $C$ is ready if it realizes every ordered vector of total $C$. Any number of units is ready. If $C\ge kt$, one may add any number of payments of size $t$. With one or more still unpaid, the total exceeds $kt$, and averaging finds a label that can pay the next one. This argument imposes no divisibility requirement.

Start with the units. Build up the prefix payments by increasing width. The preceding batch has total at least $Nw_i\ge kw_{i+1}$. This certifies readiness even if several widths coincide. The whole prefix account is at least $Xu\ge k^2$ and at least $ku$. Before spending it, pay all stars in the hubs backwards. Each costs at most $u$, so a positive cost is covered by averaging. The balances left for the prefix account are now realized exactly. The induction in the formal proof builds the account from its narrow end and consumes the rows from its wide end. Rounding the starting order up adds at most one. This proves Theorem A.

## 5. What survives exclusions

In the lower-bound argument take an arbitrary symmetric colouring $c$ on a finite set $S$. Ignore loops. A route is a rainbow loose chain with designated endpoints corresponding to labels $0$ and $2l$ for length $l$. Routes can be reversed. They concatenate if their vertex sets meet only at the joining endpoint and their colours are disjoint. A route of length at least $m$ gives a copy of $T_m$ by taking a prefix.

A vertex supplies $l$ at budget $h$ if a route of length $l$ from it survives every exclusion of at most $h$ vertices other than the start and at most $h$ colours. Define the height to be the length of the longest initial segment of the following three tests that succeeds.

$$
(1,40),\qquad (2,30),\qquad (3,21).
$$

Call a positive-height vertex strong. Its height is available at budget 21. We never infer the earlier, higher-budget tests from a later test.


<!-- page -->

## 5.1. Local exclusions

Suppose no route has length at least $m$, where $m$ is seven or eight. A route of length $l$ between positive heights $a,b$ is impossible if $l+a+b\ge m$. Extend at one end, reverse the result and extend at the other. Whenever another extension is needed, at most seven triangles have already been drawn. They use at most 21 colours and 14 vertices other than the endpoint. This explains the last budget.

**Lemma 1.** At each vertex $v$ there are sets $U_v,F_v$ of at most 40 vertices and 40 colours with $v\notin U_v$. Every one- or two-triangle route from $v$ to a vertex of at least its height meets one of these exclusions.

**Proof.** At height zero take witnesses to failure of the first test. Any surviving longer route starts with a surviving one. At height one take the witnesses to failure of the second. A surviving single triangle to a strong vertex could be extended using its first test. At height two take witnesses to failure of the third. A surviving single triangle to height at least two could be extended by two, and a double by one. The larger budgets cover both the witnesses and the route already drawn.

At height three, a two-triangle route joining two vertices of height three is impossible by the extension argument. If some single triangle at $v$ reaches height three, put its other two vertices and its three colours on the lists. A second single triangle reaching height three and avoiding the lists would concatenate with the reverse of the first. If there is no first triangle, take empty lists. This proves the lemma.

**Two uses.** Add to $F_v$ the colours of edges from $v$ to $U_v$ to give a list $L_v$ of size at most 100. A rainbow triangle at $v$ containing a second vertex of at least its height must use a colour in $L_v$. This rule restricts to subsets, and heights and lists stay fixed. We keep $U_v,F_v$ separate as well, since two-triangle routes need the original exclusions.

<!-- page -->

## 6. Counting large rows

For a group of labels $B$ let $N_B(v)$ be its neighbours at $v$ and $m_B$ the sum of these degrees on $S$. Thus $m_B$ counts ordered edges. Let $s=|S|$. Each label occurs on at most $A$ unordered edges and each label in $B$ on at most $b$. The cap used in a proof may exceed the actual count. Assume $1\le b\le d$, $A\le b^2$ and set $M=db$. Require integers $t>0$ and $p\ge b$ satisfying

$$
sAt\le M^2,\qquad Ad\le tM,\qquad p^2\le M,\qquad s^2 b\le p^4. \tag{1}
$$

**Lemma 2.** Put $H_B(d)=\{v:|N_B(v)|>10^7d\}$. Then

$$
m_B\le 32\cdot10^{17} M+2\sum_{v\in H_B(d)}|N_B(v)|. \tag{2}
$$

**Proof.** We give the fixed-height argument of [3] and the four-height reduction. Suppose first that all $B$-degrees are at most $d$. Split ordered edges by both heights, reversing when necessary to put the larger first. In each class restrict the observers to vertices at most as high as the first endpoint. Suppose we can select $10^{10}M$ distinct samples $(x_i,y_i)$ of one class. Each coordinate has multiplicity at most $d$.

**Thinning.** For lists $D_x$ of at most 101 labels count pairs of samples with $y_i\ne x_j$ and $c(y_i,x_j)\in D_{x_i}$. With at most $a$ values of the first coordinate and multiplicity at most $h$, the cost is at most $202aAh$. Fixing $x_i$ permits at most $202A$ ordered edges $(y_i,x_j)$, which determine $i$ and leave at most $h$ choices of $j$.

Keep the larger part according as multiplicity is at most $t$ or greater. In the first case use $a\le s,h\le t$. In the second use $at\le10^{10}M,h\le d$. By (1) both costs are at most $10^{13}M^2$. The estimate survives restriction. Repeat on the other coordinate, retaining at least one quarter of the original samples.

<!-- page -->

## 6.1. Two-sample comparison

**One observer.** For every observer $u$ we can enlarge $L_u$ by at most one colour to $D_u$ so that $u$ misses both ends of at most $11\cdot10^6M$ retained samples. A hit means equality of vertices or an edge whose colour is listed at the observer.

Indeed, among samples missed with the original list, discard those with edge colour on the list, at cost at most $200A$. If the sample colour recurs on either spoke to $u$, there are at most $2db$ possibilities, by the degree bound at $u$ and the cap on a colour in $B$. All remaining samples have equal spoke colours by the list rule at $u$.

Compare two equal-spoke samples using the edge $x_i y_j$. Coincidences cost at most $10^{10}Md$. Cross colours in $L_u$ or equal to one of the two spoke colours cost at most $2\cdot10^{13}M^2$ pairs by thinning. Use lists indexed by $y_i$ and $x_j$, which recover the respective spoke colours. Otherwise the two spoke colours are equal by the rule at $u$, since $x_i$ is of top height here. If more than $10^7M$ equal-spoke samples occur, one sample has at most $10^7M$ exceptions. Add its spoke colour. If there are fewer, no extra colour is needed.

**Mutual lists.** Take two populations of sizes $a,b'$ with one chosen vertex coordinate of multiplicity at most $d$ on each side. For lists of at most $q$ colours, coincidences or edges listed at both ends cost at most

$$
ad+b'qt+aqh,\qquad th\ge 2Ad^2,\quad t>0. \tag{3}
$$

The diagonal costs $ad$. A colour on at most $t$ first lists costs at most $t$ per second mention. At most $aq/t$ other colours occur and each accounts for at most $2Ad^2$ ordered pairs by the global cap and the multiplicities.

<!-- page -->

## 6.2. Finishing the degree estimate

Take the retained samples $(x,y)$ for which $c(x,y)$ is missing at $x$ on the enlarged list. Denote their number by $l$. Compare $(x,y)$ and $(w,z)$. Test $w$ against $(x,y)$, discarding the following pairs.

1. The observer $w$ misses both ends. This costs at most $11\cdot10^6 l M$.
2. Either cross edge from $w$ is a coincidence or is listed at both ends. Each costs at most $304lM$ by (3) with $q=101,t=M,h=2M$.
3. The colour of $yw$ is on $D_x$. This costs at most $10^{13}M^2$ by thinning.
4. The sample colour occurs on either cross edge to $w$. This costs at most $2lbd$ by the cap and multiplicity.

Test $z$ too, omitting test 3, and interchange the samples for two more tests. In a surviving pair the four vertices are distinct and each vertex lists exactly one of its two cross edges. Indeed each must list at least one, and no cross edge can be listed twice. If $x$ fails to list $xw$, the triangle $xyw$ uses no colour on $D_x$. Since $w$ and $x$ have equal height, it cannot be rainbow. Test 4 forces $c(x,w)=c(y,w)$, so $w$ lists both, impossible. Thus $x$ lists $xw$ and by symmetry so does $w$, again impossible. Hence

$$
l^2\le 4(12\cdot10^6 l M+10^{13}M^2),\qquad l\le10^8M.
$$

The same estimate holds in reverse orientation. For samples listed by both endpoints, a colour on $a$ lists costs at most $\min(a^2,2b)$. For $s>0$ this is at most $2p^2a/s$ by (1), splitting at $sa=p^2$. Summing gives at most $404M$. The empty case is immediate. These three bounds cannot cover the retained quarter.

With sixteen height pairs and reversals the total mass is at most $32\cdot10^{10}M$. Delete $H_B(d)$ and apply that bound with $10^7d$ in place of $d$, preserving (1). Charge twice the sum of deleted degrees. This proves (2).

<!-- page -->

## 7. Useful leaves and connections

Let $D$ be a group with cap $d$, where $A\le d^2$, and let $Y_0=N_D(v)$. A leaf $y$ is useful at budget $h$ if after every exclusion of at most $h$ vertices and $h$ colours there is an allowed $x\in Y_0$ with $c(v,x),c(y,x)$ distinct and allowed. We write $c_{vx}=c(v,x)$ below.

**Completion estimate [2].** There are at most $1+2(h+hd+d)+2hd$ failures. For each failing leaf fix blocking sets. Exclude its forbidden vertices, leaves whose spoke at $v$ has a forbidden colour, and neighbours of $y$ in colour $c_{vy}$. This costs at most $h+hd+d$ per failure. Two different failures outside each other's exceptions must both list the joining colour, by testing each as the other's completion. A colour on $a$ such lists costs at most $\min(a^2,2A)\le 2da$ ordered pairs. Count both directions of the exceptions and the diagonal, then divide by the number of failures if positive.

In particular $|Y_0|>1000d$ makes $v$ strong. Pick a useful leaf at budget 60 outside the excluded vertices and with spoke colour allowed, then complete while excluding the leaf and its spoke colour too. Any subset of more than $4\cdot10^6d$ leaves contains a **fan**, a set $Y$ of more than $3\cdot10^6d$ leaves useful at budget 60.

**Connections [3].** For distinct $v,w$, let $P_i(v,w)$ mean that after excluding any 50 vertices other than $v,w$ and any 50 colours other than $i$, some route of length one or two from $v$ to $w$ remains. The reserved colour $i$ need not occur. Exclusions of smaller sizes are included. This relation is symmetric.

If $v$ is no higher than $w$, $w\notin U_v$, and $P_i(v,w)$ holds, then $i\in F_v$. Otherwise apply the definition with the two exclusions of Lemma 1.

<!-- page -->

## 7.1. A rectangle of two neighbourhoods

Let $Y$ be a fan at $v$ as above. At $w\ne v$ suppose $Z=N_B(w)$ has size greater than $10^4b$, with $b\ge d$ and $B$ of cap $b$. Require either $b=d$ or

$$
4|N_B(y)|\le |Z|\quad\text{for every }y\in Y. \tag{4}
$$

**Rectangle lemma [3].** Suppose more than $10^4d$ leaves $y\in Y$ have $y\ne w$ and $c_{wy}=i\ne c_{vy}$. Then $P_i(v,w)$ holds.

**Proof.** Call these leaves $Y'$. Given the exclusions in the definition, choose $(y,z)$ in $Y'\times Z$ to use a triangle $wyz$ and a completion at $vy$. For each $y$, exclude $z$ forbidden or equal to $y,v$, with $c_{wz}$ forbidden or equal to $i,c_{vy}$, or with $c_{yz}=c_{vy}$ on an actual edge. This costs at most $110b$ per row. For each $z$ exclude $y$ forbidden or with $c_{vy}$ forbidden, at cost at most $100d$. Pairs with the cross colour forbidden or equal to $i$ cost at most $102A$.

Finally, equality $c_{yz}=c_{wz}$ costs at most a quarter of the rectangle. Under (4) count by rows. For $b=d$ count by columns, each costing at most $b$ choices. All exclusions together leave a pair, since $A\le d^2$ and both dimensions exceed their respective bounds. Its triangle at $w$ is rainbow and avoids $c_{vy}$. Complete at $vy$ using the useful leaf property with the old exclusions, used vertices, triangle colours and $c_{vy}$ excluded. Each new set has size at most 60. Reversing one triangle if necessary gives a two-triangle connection.

The condition on rows matters when $b$ is much larger than $d$. A bound of $b$ per column then need not leave a pair. Section 11 ensures (4) simultaneously for three different groups.


<!-- page -->

## 8. A bound on missing connections

Keep the setup of Section 7.1, with the same fan $Y$ and possibly many choices $w\in T$. Write $a$ for an actual cap on $D$, which can be smaller than $d$, and assume $A\le ad$. Fix a set $F$ of at most 80 colours. Suppose that for each $w\in T$ there is $F_w'\subseteq F$ containing all $i$ with $P_i(v,w)$ but missing $c_{vw}$. We assume $w\ne v$.

**Lemma 3.** Under these assumptions $|T|\le 3a$.

**Proof.** Fix $w$. The failure of $P_i(v,w)$ for $i=c_{vw}$ gives blocking sets $U,G$ with $i\notin G$. Put $Q=G\cup\{i\}$. Apart from $y\in U$ or $c_{vy}\in Q$, any $y$ with $c_{wy}\ne c_{vy}$ must have $c_{wy}\in Q$. Otherwise $vwy$ is an allowed rainbow triangle. The case $y=w$ was already discarded. Each colour in $Q$ outside $F_w'$ occurs this way at most $10^4d$ times by the rectangle lemma. Hence all but $10^6d$ leaves satisfy

$$
w\ne y,\qquad (c_{wy}=c_{vy}\quad\text{or}\quad c_{wy}\in F).
$$

For a fixed $y$ equality of the two spoke colours costs at most $a$, since the common colour is in $D$. Occurrence in $F$ costs at most $160A$ over the whole rectangle, counting ordered edges. Thus

$$
|T||Y|\le 10^6d|T|+a|Y|+160A.
$$

Use $|Y|>3\cdot10^6d$ and $A\le ad$ to obtain the stated bound. This is the rectangle estimate of [3] with room for an additional list. Applied with $F$ empty, it excludes all but $3a$ partners from having no connection at all. When using it to retain partners outside $U_v$ and different from $v$, we lose at most $3a+41$ in total.

<!-- page -->

## 9. A graph of permitted connections

Fix a global list $F$ of size at most 40. Call two vertices **linked** if each is outside the other's vertex list and for some $i$ we have

$$
P_i(v,w),\qquad i\notin F,\qquad (i\notin F_v\quad\text{or}\quad i\notin F_w).
$$

Along a link the heights differ. Oriented from lower to higher, the reserved colour belongs to the lower list and misses the higher list by Lemma 1. We use auxiliary vertex colours that distinguish linked strong vertices in a specified set. These colours have no role in the original edge counts.

**Lemma 4.** Take groups $B,D$ both of cap $b$ with $A\le b^2$, and an additional actual cap $a\ge 1$ for $D$. Let $t>0$, $A\le ta$ and $A\le ab$. Take $X$ of at least $1000t$ vertices of $D$-degree greater than $4\cdot10^6b$ and $Y$ of at least $1000a$ vertices of $B$-degree greater than $4\cdot10^6b$. Then a linked pair exists between them.

**Proof.** Put $G_v=F_v\cup F$. Set aside pairs meeting either vertex exclusion, coincidences and edges listed in both $G_v,G_w$. By (3) with multiplicity one, list size 80 and $h=2a$, the total is at most

$$
40(|X|+|Y|)+|X|+80t|Y|+160a|X|.
$$

If no link exists, for each remaining $(v,w)$ every possible reserved colour belongs to $G_v\cap G_w$. This intersection misses $c_{vw}$. At each $v$ use a fan in its $D$-neighbourhood and apply Lemma 3 with $d=b$, common set $G_v$ and the partner-specific intersections. It leaves at most $3a$ remaining partners. Adding $3a|X|$ to the previous bound gives strictly less than $|X||Y|$, a contradiction.

Consequently any two such sets individually constant in a proper auxiliary colouring must have different auxiliary colours. This permits extracting many distinct colours without finding a single clique of mutually linked representatives.

<!-- page -->

## 10. Four groups force eight triangles

Assume the absence of eight triangles in a rainbow chain. Take an integer $R\ge 16$, put $p=9$, $n=R^{p+1}$, $A=R^{p+2}$, and $m_0=10^{20} R^p$. Assume all label counts are at most $A$ and that there are four disjoint groups, each of $m_0$ labels. The counts within each group are constant at $R^j$ for $j=9,8,7,6$ respectively.

**Large rows.** We give the calculation also for $p=7$ and $j=7,6,5$, needed for seven triangles. In (1) use $b=R^j$, $d=4R^p$, $t=R^p$ and auxiliary integer $R^e$. The entries below give $e$ in the order of the listed $j$.

$$
p=9\quad (9,8,8,7)\qquad p=7\quad (7,6,6).
$$

Indeed $p+3\le 2j$, $j\le e$, $2e\le p+j$, and $2(p+1)+j\le4e$. These inequalities imply the cap and all four tests in (1). The mass $2m_0 R^j$ exceeds the first term of (2) by more than $2\cdot10^4 R^{j-1}n$. Hence there are at least $10^4 R^{j-1}$ vertices of degree greater than $4\cdot10^7 R^p$ in that group.

![The first three groups feed the comparison at seven triangles. All four feed it at eight.](groups.svg)

**Contradiction at eight.** Take $F$ empty. Positive heights are a proper three-colouring of the linked vertices. In each group select a largest height class among the large rows, retaining at least $1000 R^{j-1}$ vertices. For a smaller exponent $j$ and a larger one $l$, use Lemma 4 with $b=R^9$, $a=R^j$, $t=R^{j-1}$. Indeed $2j-1\ge 11$ and $l-1\ge j$. Thus the four classes need four distinct heights, a contradiction. Section 12 provides the actual counts.

<!-- page -->

## 11. A common vertex for seven triangles

Assume now that no rainbow chain of seven triangles occurs. Use $p=7$, $n=R^8$, $A=R^9$ and four groups with exponents $7,6,5,4$ and the same formula for $m_0$. Let $T$ be the union, over the first three groups, of vertices of degree greater than $10^7R^7$ in the group. Summing degrees gives $10^4|T|\le m_0$.

**Lemma 5.** In the fourth group $D$ there is a strong vertex $z$ having a fan $Y$ of parameter $R^5$ outside $T$.

**Proof.** Use (1) with cap $b=R^5$ even though the actual cap is $a=R^4$. Use $d=R^6$, $t=R^4$, and auxiliary integer $q=\lfloor\sqrt{R^{11}}\rfloor$. We have $R^5\le q$, $q^2\le R^{11}\le 4q^2$ and $R^{21}\le q^4$ since $R\ge 16$. These verify the square conditions, and the other two follow by comparing powers.

Suppose every row of degree greater than $10^7R^6$ has at most $4\cdot10^6 R^5$ leaves outside $T$. At each such vertex $v$, more than half its leaves are in $T$, useful at budget 101 and have $c_{vy}\notin L_v$. Indeed the failures of usefulness cost at most $1+2(101+101b+b)+202b$, and the listed spokes at most $100b$.

For each of these remaining leaves, $c_{vy}$ must belong to $L_y$. Otherwise take the list of the lower endpoint of $vy$ and complete the edge to a rainbow triangle while excluding that list and $c_{vy}$ from the two new edges. This violates the list rule. Each $y\in T$ can thus be charged at most $100a$ times by the actual cap. The sum of the large degrees is at most $200a|T|$. Formula (2) gives

$$
2m_0 R^4\le 32\cdot10^{17} R^{11}+400a|T|,
$$

which is impossible. A row violating the supposition supplies the fan and strength by Section 7.

<!-- page -->

## 11.1. Two colours instead of three heights

Apply Lemma 3 with the empty list to the fan of Lemma 5, $d=R^5$, $a=R^4$, $b=R^7$. For each of the first three groups condition (4) holds at every large row of Section 10 because the fan avoids $T$. Here $ad=A$. After losing at most $3R^4+41$ vertices from each group, the retained vertices $v$ lie outside $U_z$ and admit some $P_j(z,v)$. Call them near. Each group retains at least $4000 R^{l-1}$ near vertices for its exponent $l$.

Use $F=F_z$ in the link relation. On the near strong vertices use two auxiliary colours. Give colour one to every height-three vertex. Also give it to a height-two vertex if either $z$ has height at least two or the vertex is linked to some near height-one vertex. Give all others colour zero.

**Lemma 6.** This colouring is proper on links.

**Proof.** A link from height one reaches a vertex of colour one. Thus a failure must use a link from height two at $v$ to height three at $w$, with $v$ of colour one. Write $i$ for its reserved colour, in $F_v$ and outside $F_z$. If $z$ has height three, the connection from $z$ to $w$ already gives length at least seven after extensions. If $z$ has height two, reserve $j$ on the connection from $z$ to $v$. Then $j\in F_z$, so $j\ne i$. Concatenating gives length at least two between heights two and three.

If $z$ has height one, take a near height-one vertex $y$ linked to $v$. The colour $h$ reserved on this link is outside both $F_z$ and $F_v$. The connection from $z$ to $y$ reserves a colour in $F_z$. These three reservations are distinct. Their successive connections give length at least three between heights one and three, again impossible after extensions.

<!-- page -->

## 11.2. Why the reservations suffice

In either concatenation in Lemma 6 the named vertices are distinct. Near vertices differ from $z$, and all other successive heights strictly increase. Realize the first connection while excluding all later named vertices beyond its endpoint and all later reserved colours. At subsequent connections also exclude every used vertex except the current endpoint and every used colour. The current reservation was protected in advance. At most four triangles precede the last connection, so the allowance of 50 vertices and 50 colours suffices. Apply the sequential extension argument of Section 5.1 as soon as the connections are drawn. This completes Lemma 6.

![Three reserved colours along the seven-triangle obstruction](link.svg)

Now retain a largest auxiliary colour in each of the three groups. Lemma 4 applies for the smaller exponent $j$ of any pair with $b=R^7$, $a=R^j$, $t=R^{j-1}$. The key check is $2j-1\ge 9$. The three selected classes must have different auxiliary colours. This contradicts Lemma 6.

The fourth group has a different function here. Using $a=R^4$ and $t=R^3$ directly in Lemma 4 would require a product covering $A=R^9$. The proof uses the small group to find one common vertex instead. Missing this distinction would leave a gap in the exponent $8/7$.

## 12. From counts to the least start

Use $p=7$ for seven and $p=9$ for eight. Take $P=8\cdot10^{20}$ and suppose

$$
P R^p\le k,\qquad 2k\le R^{p+1}=n.
$$

Then $R\ge 16$ when $R$ is positive. Choose four disjoint groups of $m_0=10^{20}R^p$ labels and give them the four counts in decreasing order, starting at $R^p$. This uses at most $k/2$ labels, each needing at most $k$ edges. The total is affordable since $n\ge 2k$.

<!-- page -->

## 12.1. Rounding and conclusion

Divide the remaining edges as evenly as possible among the other labels. Every count is at most $n^2/k+1$ and hence at most $R^{p+2}$ by the lower bound on $k$. One may realize this vector by partitioning an enumeration of all edges. The preceding arguments apply to **every** realization. Thus every valid start is strictly larger than $n$.

For each sufficiently large $k$ take $R=\lfloor k^{1/p}/P\rfloor$. We have $R\ge 1$, $P R^p\le k$ and $k^{1/p}\le 2PR$. Eventually $R\ge 2(2P)^p$, so $2k\le R^{p+1}$. Also

$$
k^{1+1/p}\le (2P)^{p+1}R^{p+1}.
$$

This proves both lower bounds of Theorem B for all sufficiently large integers, with no restriction to powers. The upper bounds use Theorem A at $r=3,4$. Together they determine the two orders up to constant factors.

**Boundary.** The proof gives no matching lower bound starting at nine. A vanishing sequence of upper exponents alone does not establish infinitely many distinct orders. In particular it does not exclude a linear threshold for all sufficiently long fixed chains. The auxiliary link argument uses three positive heights and a specific two-colour reduction. Longer strings of links require control of colour repetitions beyond consecutive reservations. Neither optimal constants nor a classification of all graphs of degeneracy two are claimed.

## References

[1] Z. Wu and J. Yan. Distribution of colours in rainbow H-free colourings. arXiv:2309.05606v1, 11 September 2023. Definition 1.3, Question 1.5, Theorem 1.9.

[2] QingCaiA. Four-triangle path. rainbow-loose-paths, commit a0b6204, 13 December 2026. Completion and two-sample counting.

[3] QingCaiA. When a sixth triangle changes the quota threshold. rainbow-long-chains, commit 0877003, 13 December 2026. Prefix payments, sample thinning, excluded routes and rectangle arguments.

The accompanying theorem index gives exact sources, the Lean declarations and the verification record. Code is licensed under MIT. Text and figures are licensed under CC BY 4.0. No independent peer review is implied.
