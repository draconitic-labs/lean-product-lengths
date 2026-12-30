# Equal products with consecutive numbers of factors

Deleting at most 50,000 integers from $1,\ldots,10^9$ always leaves five distinct integers with $u_1u_2=v_1v_2v_3$. One factor against two can fail. For instance, if the first 50,000 numbers are deleted then every product of two remaining numbers exceeds $10^9$. In that interval an example with two against three is

$$
409558191\cdot408966358=66994189\cdot50001\cdot50002.
$$

More generally, suppose $0<a<b$ are integers. For each $N$, allow up to $e=\lceil N^{a/b}\rceil$ deletions. The worst case for the *shorter* side of a shortest identity with consecutive lengths is eventually

$$
r=\left\lfloor\frac{b}{b-a}\right\rfloor.
$$

Precisely, for all sufficiently large $N$, every allowed set has a relation with exactly $r$ factors against $r+1$, with all $2r+1$ entries distinct. Some allowed set has none of lengths $j,j+1$ with $1\le j<r$. For example, $a/b=2/3$ gives $r=3$. The ceiling matters at the transition values.

This is [ProductLengths.cutoff](Lengths/Powers.lean). The two integer conditions on $r$ in its statement are $(r-1)b\le ar$ and $a(r+1)<rb$. They are equivalent to $r\le b/(b-a)<r+1$. The integer function `upperRoot` takes a ceiling by finding the first $e$ with $N^a\le e^b$.

## A finite test

Let $H,e,N,r$ be positive integers with $e\le N$. Suppose

$$
H^r\le N,\qquad H(2e+4r+3)\le N,\qquad
\binom{\pi(H)}{r}>e,\qquad N^{r-1}\le e^r.
$$

Then the same conclusion holds with deletion budget $e$ and shorter length $r$, even before taking a limit. For the opening example, $H=8192$ suffices. See [sharp](Lengths/Finite.lean) and [billion](Lengths/Scale.lean).

1. The products of $r$ different primes at most $H$ are distinct and lie in the interval. At least one such product $a_0=p_1\cdots p_r$ survives.
2. For each $p_i$ choose an unused pair $m_i,p_i m_i$ among the survivors. There are $2e+4r+3$ candidate multipliers. At most $2e$ are lost to deletions. At most $2(1+2r)$ more conflict with $a_0$ or the earlier pairs.
3. Multiply these pairs to get $\prod_i(p_i m_i)=a_0\prod_i m_i$. This proves the upper bound using only the first three conditions.
4. Delete $1,\ldots,e$. For $1\le j<r$, the last condition gives $N^j\le e^{j+1}$. Every product of $j+1$ survivors is strictly larger.

The [integer window](Lengths/Window.lean) eliminates the prime count. For $e\ge4r+3$ and $12e\le N$, it suffices to have

$$
N^{r-1}\le e^r,\qquad e(4er\lceil\log_2 N\rceil)^r<N^r.
$$

Take $H=\lfloor N/(3e)\rfloor$. Use $\pi(H)\lceil\log_2 N\rceil\ge H$, $4eH\ge N$, and $\binom{k}{r}r^r\ge k^r$ for $k\ge r$. In the polynomial case the strict inequality follows since every fixed power of $\log N$ grows more slowly than $N$.

## Relation to Erdős 786

[Shisheng Li](https://arxiv.org/abs/2609.37471) answered [Erdős 786](https://www.erdosproblems.com/786). [Yi Yu](https://zenodo.org/records/24804843) then proved, for all large $N$, that deleting up to a constant times $N^{r/(r+1)}$ entries leaves a relation of lengths $r$ and $r+1$ with all entries distinct. The existence half of the polynomial cutoff above follows from Yu’s theorem. The finite test, the billion example and the Lean proof are what this repository adds.

These results concern the lengths needed when very few entries are missing. A [separate argument](BOUND.md) deals with a deletion fraction $\delta$ tending to zero more slowly than any power of $N$. In that range it gives $(1+o(1))\log N/\log(1/\delta)$ for the worst shorter length. The argument in that note is on paper. Its [missing multiples estimate](Lengths/Missing.lean) and [exchange rule](Lengths/Carry.lean) are formalized. The finite test, integer window and polynomial cutoff above are fully formalized.

## Check the proofs and examples

Use Lean and Mathlib 4.36.0 with the committed manifest.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 examples.py
```

The audit prints the axiom dependencies of 32 theorems. The Python examples include the two intervals ending at a billion and at $10^{18}$, two targeted patterns of 50,000 deletions, and 63,389 small cases. They need only the standard library.
