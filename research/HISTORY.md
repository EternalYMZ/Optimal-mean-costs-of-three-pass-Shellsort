# P01 · Optimal mean costs of three-pass Shellsort

This research chronology uses the dates of the underlying project records. Where a public Git commit is cited, its recorded timestamp is shown in UTC. The input model throughout is a uniform permutation of distinct keys. A legal three-pass table satisfies $n>h>g\ge2$ and ends in 1. Each chain is processed by ordinary linear insertion, and the table is fixed before the input is read.

## 2026-11-17 · Exact accounting and a three-pass construction

A tagged threshold representation follows one original key and the sets of keys below and above it. Local sorting moves their counts as ordered prefixes. The same finite state evolution can be used for every prescribed gap word, with a reward for actual shifts or key comparisons. It gives an exact finite expectation formula with a state space that may grow rapidly. For the three-pass upper bound, independence across first-pass source chains and cancellation across complete residue cycles control the displacement left by two passes. With $q=\lfloor n^{1/4}\rfloor$, $(q^2+1,q,1)$ supplies an $O(n^{3/2})$ upper bound. [Proof development in Chapters 01–04](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/62efd13cf/Shellsort-P01_en)

## 2026-11-18T19:44:13Z and 2026-11-21T11:41:51Z · From the construction to every table

An early Lean snapshot recorded three-pass bounds. The subsequent public formalization bounded both mean costs from below for every legal gap pair, including noncoprime gaps. The proof splits by scale and common divisor. In the difficult coprime regime, it measures fluctuation on circular arcs around a tagged key and charges the resulting deviation to the actual final insertion pass. Together with the explicit upper-bound table this gives order $\Theta(n^{3/2})$ for each separately minimized mean. [Early formal snapshot](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/commit/318307acb) · [All-gap formal snapshot](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/commit/f83ba5cca)

## 2026-11-25T11:30:28Z · Leading coefficient and minimizing gap families

The fixed-divisor limit was made uniform on compact positive windows of $h/\sqrt n$ and $g/n^{1/4}$. An all-gap scale criterion, a uniform penalty for noncoprime tables, and certified quadratures gave the common coefficient $\kappa$ for the two separately minimized means, with $0.60822153\le\kappa<0.60827485406$. Attaining this coefficient requires eventual coprimality and convergence in distance to the set of minimizing normalized pairs. [Certified coefficient and minimizing families](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/commit/59213850d)

## 2026-11-26T10:52:32Z · Actual-cost formulation of the reference error

Finite Bernoulli coupling was connected to the executed final insertion count. This placed the Janson–Knuth binomial reference and the actual cost in a common arc decomposition. The subsequent all-parameter proof bounds the absolute discrepancy by $\pi^2g^3h^{3/2}/(2\sqrt3)$ for ordered positive coprime gaps. [Finite coupling revision](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/commit/86868d7f2) · [Full first-error kernel receipt in P02](https://github.com/EternalYMZ/Three-pass-Shellsort-inversion-error/blob/f4df192a4/research/janson-knuth/lean/receipts/first-error.json)

## 2026-12-01T07:57:51Z · Quantitative minima and a four-pass application

The formal quantitative law gives additive $O(n^{5/4})$ errors for the unrestricted and noncoprime three-pass minima around their respective leading terms, for shifts and comparisons separately. The same law supports exact optimization in the restricted four-pass family $(dH,dG,d,1)$ with $d\ge2$, through the within-class three-pass costs and a cross-class terminal cost. [Proof release](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/commit/f03e63288) · [Theorem and replay index](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/f03e63288/audit/p01-paper)
