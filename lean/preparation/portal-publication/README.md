# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gilman’s Question 4.5 on the extremal arborescence ratio of the six-neighbor circulant

## Original statement

    For every integer $n\ge 7$, let $C_n=\operatorname{Cay}(\mathbb Z/n\mathbb Z,\{\pm1,\pm2,\pm3\})$. For a connected simple graph $H$ with all vertex degrees even, let $R(H)=\operatorname{maxarb}(H)/\operatorname{minarb}(H)$, where the extrema range over all Eulerian orientations of $H$. Is it true that every such graph $H$ on $n$ vertices satisfies
    $$
    R(H)\le R(C_n)?
    $$

## Source or original work

    Pico Gilman, Ratios of Bounds on Arborescences, arXiv:2612.00800v1, 1 December 2026. §4, Question 4.5, p. 17. The Cayley graph is defined on pp. 15–16, and Theorem 1.8 on p. 3 gives the range N ≥ 7.

## Definitions and assumptions

    An Eulerian orientation assigns one direction to each edge and has equal in-degree and out-degree at every vertex. On a connected graph every such orientation is strongly connected. Orienting an Euler tour gives at least one orientation, and the orientations form a finite set. In each orientation count the spanning trees in which every edge points toward the chosen root. By the root independence noted in §1.1, label the vertices by $0,\dots,n-1$ and use root $0$. Every count is positive, and the minimum and maximum are attained. In $C_n$, adjacency is given by differences $\pm1,\pm2,\pm3$ modulo $n$.
