# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite induced Andrásfai or Vega blow-ups in maximal triangle-free graphs (Łuczak–Polcyn–Reiher Conjecture 5.6)

## Original statement

    Let $G$ be a maximal triangle-free graph with property $\mathcal{D}_4$, and let $W\subseteq V(G)$ be finite. Then there is a finite set $U$ with $W\subseteq U\subseteq V(G)$ such that the induced subgraph $G[U]$ is a blow-up of an Andrásfai graph or a Vega graph.

## Source or original work

    Tomasz Łuczak, Joanna Polcyn and Christian Reiher, Strong Brandt–Thomassé Theorems, arXiv:2406.10745v1 (15 June 2024), DOI 10.48550/arXiv.2406.10745. §5.2 (Infinite graphs), Conjecture 5.6, printed and PDF p. 39.

## Definitions and assumptions

    The graph $G$ is simple, undirected and has a nonempty vertex set, which may be finite or infinite. Maximality means that adding any missing edge on the same vertex set creates a triangle. The set $W$ may be empty.
    
    Property $\mathcal{D}_4$ means that for each $m\in\{1,2,3,4\}$ and each sequence $(x_1,\ldots,x_{3m})$ of vertices, some vertex $y$ satisfies
    
    $$
    \bigl|\{j\in\{1,\ldots,3m\}:\{x_j,y\}\in E(G)\}\bigr|\ge m+1.
    $$
    
    Repeated vertices are allowed and each adjacent position counts separately.
    
    A blow-up replaces every vertex of the base by a nonempty independent set and has exactly the edges of the complete bipartite graphs between classes corresponding to base edges. The bases are the graphs $\Gamma_i$ for $i\ge 1$ from §1.1 and $\Upsilon_i^{\mu\nu}$ for $i\ge 2$ and $\mu,\nu\in\{0,1\}$ from §4.
