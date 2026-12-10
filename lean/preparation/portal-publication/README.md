# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Merca–Schmidt’s Conjecture on the Degenerate Lambert-Series Inverse

## Original statement

    Let $A_m=p(m+1)$ and $B_m=p(m-1)$. Merca and Schmidt conjectured that for every pair of integers $1\le k\le n$, the inverse entry satisfies
    $$
    \begin{aligned}
    s^{(-1)}_{n,k}={}&p(n-k)
     -\sum_{\substack{1\le i\le n\\2i+1\mid n-i}}
        p\!\left(\frac{n-i}{2i+1}-k\right)\\
     &+\sum_{m=2}^{n}
        \sum_{\substack{1\le i\le n\\ A_m(2i+1)\mid n-A_m i-B_m}}
        p\!\left(\frac{n-A_m i-B_m}{A_m(2i+1)}-k\right).
    \end{aligned}
    $$
    
    Each sum includes only terms satisfying its displayed divisibility condition. An empty sum is zero.

## Source or original work

    Mircea Merca and Maxie D. Schmidt, Factorization Theorems for Generalized Lambert Series and Applications, arXiv:1712.00611v1 (2 December 2017). Remark 2.7, equation (5), p. 9. The unweighted series and its factorization are on pp. 7–8.

## Definitions and assumptions

    Work with formal power series in $q$. Put $C(q)=(q;q)_\infty=\prod_{j\ge1}(1-q^j)$, and let $p(t)=[q^t]C(q)^{-1}$ for $t\ge0$, with $p(t)=0$ for $t<0$. Thus $p(t)$ counts ordinary partitions for $t\ge0$, and $p(0)=1$.
    
    For each positive integer $N$, take the matrix $S_N=(s_{n,k})_{1\le n,k\le N}$ given by
    $$
    s_{n,k}=[q^n]\frac{C(q)q^k}{1-q^{2k+1}}.
    $$
    Its columns come from multiplying the unweighted Lambert series $\sum_{k\ge1}a_k q^k/(1-q^{2k+1})$ by $C(q)$. Since $S_N$ is lower triangular with diagonal entries $1$, the $(n,k)$ entry of $S_N^{-1}$ is independent of $N\ge n$ for $1\le k\le n$. Denote it by $s^{(-1)}_{n,k}$.
