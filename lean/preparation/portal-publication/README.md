# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 1 on Signed Dyck Paths and Cycle Walks

## Original statement

    Show that for all such $k$ and $n$,
    $$
    c_{2n+1}^{(m)}=(U_k^{2n+1})_{0,1},\qquad
    c_{2n+2}^{(m)}=(U_k^{2n+2})_{0,0}=2c_{2n+1}^{(m)}.
    $$

## Source or original work

    Johann Cigler, Some sequences and number triangles which are related to Narayana polynomials and to q-Narayana polynomials for q=-1, arXiv:2608.03363v2 (2026-09-02), DOI 10.48550/arXiv.2608.03363. §3, Conjecture 1, equation (74), p. 16.

## Definitions and assumptions

    Let $k\ge 1$ and $n\ge 0$ be integers and set $m=4k-2$. The matrix $U_k$ is the adjacency matrix of the cycle on $\{0,1,\ldots,4k-1\}$. Its $(i,j)$ entry is $1$ if $j-i\equiv 1$ or $-1\pmod{4k}$, and $0$ otherwise.
    
    For $r\ge 0$, let $c_r^{(m)}=c_r^{(m)}(1)$ be the signed sum over Dyck paths of $2r$ unit up- and down-steps from $(0,0)$ to $(2r,0)$ that stay in $0\le y\le m$. A path’s weight is the product of its step weights. Up-steps have weight $1$, and a down-step from height $j+1$ to height $j$ has weight $(-1)^{\lfloor j/2\rfloor}$. These are the $q=-1$ weights at $t=1$. The index $r$ is the semilength of the signed Dyck paths. It counts steps in the separate unweighted up-down path interpretation in equation (73) and in the cycle walks in equation (74).
