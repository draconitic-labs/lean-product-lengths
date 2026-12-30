# How many factors force an equal product?

Let $0<\delta<1$ and $[N]=\{1,\ldots,N\}$. In a set $A\subseteq[N]$ take the
shortest identity
$$
\prod_{x\in U}x=\prod_{y\in V}y,\qquad
U,V\subseteq A,\quad U\cap V=\varnothing,\quad |U|=r,\quad |V|=r+1,\quad r\ge1.
$$
Let $L(N,\delta)$ be the largest such minimum $r$ over sets missing at most
$\delta N$ integers. Use $\infty$ when an identity does not exist.

**Theorem.** For all sufficiently large $N$, uniformly for $0<\delta\le10^{-70}$,
$$
\frac{\log N}{\log(1/\delta)}-1<L(N,\delta)
\le \frac{\log N}{\log(1/\delta)-40\log 10}+642.
$$

In particular if $\delta\to0$ and $\log(1/\delta)=o(\log N)$ the worst-case
shorter length is $(1+o(1))\log N/\log(1/\delta)$.
The lower bound follows from $A=(\delta N,N]\cap\mathbb N$, since then
$N^r>(\delta N)^{r+1}$.

[Shisheng Li](https://arxiv.org/abs/2609.37471) answered both parts of
[Erdős 786](https://www.erdosproblems.com/786). An earlier
[proof with prescribed lengths](https://github.com/jackanderson123456/jsp000645-lean/blob/892409f212724ec990ee3e265a7b9dd7e4c64c39/PROOF.md)
gives the logarithmic order at a fixed deletion density, including the
interval example. We use its idea of a pair of auxiliary primes.
The changes here are to measure the two members of an exchange on
different intervals and carry the unused ratio from one large prime to
the next. The first allows a gain comparable to $1/\delta$ at each step.
The second bounds the cost of rounding by an absolute constant.

## 1. Counting missing multiples

Write $E=[N]\setminus A$. At real scale $S\le N$, put
$$
h_S(d)=\#\{m\le S/d: m\ge1,\ dm\in E\},\qquad e_S(d)=d h_S(d)/S .
$$
All multipliers and divisors are positive integers. If $e_S(d)\le a<b^2$,
the primes $p$ with $e_S(dp)>b$ satisfy
$$
\sum_p\frac1p\le\frac{a}{b^2-a}. \tag{1}
$$
Indeed, let $W$ denote their reciprocal sum. For each $m\le S/d$ let $z(m)$
count those primes dividing $m$. Then $\sum z^2\le(S/d)(W+W^2)$ by
counting multiples of one or two distinct primes. On $dm\in E$ the sum
of $z$ is at least $b(S/d)W$. Cauchy–Schwarz gives (1), including
when $W=0$.

Use the constants
$$
\eta=1/512,\quad \kappa=63/64,\quad R=\min(10^{-40}/\delta,N^\eta),
\quad B=64R,\quad \alpha=10^{-12},\quad \beta=1/256,\quad \gamma=10^{-32}.
$$
Take $N$ large enough that $R\ge 8$.
Call $d$ good at $S$ if $e_S(d)\le\alpha$. The scales used below are
$N/R$ together with $N/2^j$ for $j=0,1,\ldots,\lfloor\log_2 B\rfloor$.
At any of these scales $e_S(1)\le\delta N/S$. By (1), the primes failing
to be good at even one scale have total weight at most
$$
\frac{2\delta}{\alpha^2}(R+2 B)\le 2.58\cdot 10^{-14}. \tag{2}
$$

## 2. Choosing the extra element

Write $\theta(z)=\sum_{p\le z}\log p$. We need only the elementary
Chebyshev bounds $\theta(z)\le 2z$ for $z\ge1$ and
$\theta(z)\ge z/2$ for sufficiently large $z$.
For example the central binomial coefficient gives
$\psi(z)\ge\lfloor z\rfloor\log 2-\log(\lfloor z\rfloor+1)$ for
$\psi(z)=\log\operatorname{lcm}(1,\ldots,\lfloor z\rfloor)$ up to an
inessential bounded loss, and $\psi(z)-\theta(z)=O(\sqrt z\log z)$.
The upper bound follows from the usual primorial bound $4^{\lfloor z\rfloor}$.

Choose $a\in A$, $a>N/2$, with the following properties.

* Every prime divisor $p$ is at most $N^\kappa$ and $e_N(p)\le\gamma$.
* The factor $a_0=\prod_{p<B}p^{v_p(a)}$ satisfies $\log a_0\le64\log B$.

To see existence, partial summation bounds the reciprocal sum above
$N^\kappa$ and up to $N$ by $2(1+(1-\kappa)\log N)/(\kappa\log N)<1/16$.
The primes failing the second test in the first bullet have weight
at most $\delta/(\gamma^2-\delta)<1/1000$ by (1).
The proportion of integers divisible by a prime in either list is at
most the sum of these two bounds. For a uniform integer of $[N]$,
$$
\mathbb E\log a_0\le\sum_{p<B}\frac{\log p}{p-1}
\le 2\sum_{p\le B}\frac{\log p}{p}\le4+4\log B\le8\log B
$$
by the same partial summation. Thus at most $1/8$ fail the last test.
These losses plus $\delta$ leave a choice above $N/2$.

Write $a/a_0=p_1\cdots p_t$ with primes repeated according to multiplicity.
Reserve $a$ throughout. Our aim is to express $a$ as a product of ratios
$u_i/v_i>1$ of members of $A$, keeping all $2r$ entries distinct and
different from $a$. Then $U=\{u_i\}$ and $V=\{a\}\cup\{v_i\}$ work.

## 3. An exchange with a large ratio

Let $x,y$ be positive integers, $D=x/y$, such that
$$
B\le D\le B N^\kappa,\qquad y\le N^{2\eta}.
$$
Suppose $x$ is good at $N$ and $y$ is good at every listed scale.
Let $p$ be 1 or one of the primes from the reserved integer, so
$e_N(p)\le\gamma$.

We choose auxiliary primes $u,v$ with
$$
N^\eta\le u\le N^{2\eta},\quad D/(64R)\le v/u\le D/R, \tag{3}
$$
such that

* $e_N(xu)\le\beta$ and $e_{N/R}(yv)\le\beta$,
* $u$ is good at every listed scale,
* $v$ and $vp$ are good at $N$.

Indeed (1) and (2) bound the combined reciprocal weight of the forbidden
$u$'s and forbidden $v$'s, counting the two lists separately, by
$$
2\frac{\alpha}{\beta^2-\alpha}
+2.58\cdot10^{-14}+2\frac{\gamma}{\alpha^2-\gamma}
<10^{-6}.
$$
For $Y=N^\eta 8^i$ with $i\ge0$, $8Y\le N^{2\eta}$, pair the intervals
$(Y,8Y]$ and $(\lambda Y,8\lambda Y]$ where $\lambda=D/(8R)$.
Each pair satisfies (3) for any choices from its two intervals.
The upper endpoints are at most $8N^{\kappa+2\eta}\le N$.
In $(Z,8Z]$ the sum of $\log p$ over primes is at least $2Z$
for $Z$ large, so each interval has weight at least $1/(4\log N)$.
If every pair failed, at least one entire interval per pair would
be forbidden. Within each list the intervals are disjoint, so this would
cost at least $\lfloor\eta\log N/\log 8\rfloor/(4\log N)>10^{-6}$.

The ratio to extract is
$$
\rho=\frac{xu}{yv}\in[R,64R],\qquad D=\rho\,\frac vu .
$$
Put $T=N/(xu)$. Among the positive integers $m\le T$, at most
$\beta T$ give $xum\in E$. Since $yvm\le N/R$, at most
$\beta(\rho/R)T\le64\beta T$ give $yvm\in E$. The second estimate
uses the shorter interval. We also have
$xu\le64N^{\kappa+5\eta}=64N^{1-3\eta}$.
Consequently more than $T/2$ choices survive for $N$ large, and
$T\ge N^{3\eta}/64$. We can exclude any $O(\log N)$ previously used
values because each excludes at most two multipliers. Choose such an $m$
and use $xum,yvm$ as a fresh pair. This leaves $v/u$ and the option of
multiplying its numerator by the specified $p$.

## 4. Carrying the remainder

Start at $x/y=1/1$. While large primes remain, whenever $D<B$, multiply
the numerator by the next unused $p_i$. Whenever $D\ge B$, make the
exchange of §3, specifying the next unused $p_i$ if there is one and 1
otherwise. Replace $x,y$ by $v,u$.

Before a multiplication, $x p_i$ is good at $N$ by the preceding
exchange or the choice of $a$. Two multiplications cannot occur
consecutively since $D\ge1$ always and $p_i\ge B$. The new ratio is
at most $B N^\kappa$, and each exchange decreases it by a factor of at
least $R$ while keeping it at least 1. Thus all hypotheses persist.
The product of all extracted ratios times the current ratio equals the
product of the large primes processed so far. It follows that the number
of exchanges is at most $\log_R N$.

When no large primes remain and $1<D<B$, realize $x/y$ in one more
step. For $T=N/x$, use $xm,ym$ with $m\le T$. Take
$S=N/2^{\lfloor\log_2 D\rfloor}$, so $N/D\le S<2N/D$.
At most $\alpha T+2\alpha T$ multipliers fail. Here
$x<B N^{2\eta}$, giving ample fresh choices. When $D=1$ no pair is needed.

Finally group the prime factors of $a_0$ in any order, starting a new
block when the next factor would make the product exceed $B$. Each
nonempty block has product $b$ with $1<b\le B$. The product of two
consecutive blocks exceeds $B$, so there are at most 129 blocks.
Realize each by $bm,m$ with $m\le N/b$. At most $2\delta N$ multipliers
fail before the freshness check, and $2b\delta\le128\cdot10^{-40}$.

This gives at most $\log_R N+130$ pairs. All freshness checks exclude
at most $2(\log_R N+130)+1$ values, beginning with the reserved $a$,
so the argument is uniform. There is at least one pair because $a>1$.
If $R=N^\eta$ the bound is $512+130=642$. Otherwise substitute
$R=10^{-40}/\delta$. This proves the theorem.
