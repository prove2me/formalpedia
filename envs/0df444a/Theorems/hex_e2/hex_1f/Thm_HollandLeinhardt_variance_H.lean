-- Prove2me | Theorems.hex_e2.hex_1f.Thm_HollandLeinhardt_variance_H
-- name    : HollandLeinhardt.variance_H
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:29:56.561068+00:00
-- url     : https://prove2.me/theorems/e21f2cd3-2d06-5b74-925c-afe1b05cd77e
-- title:
--   The variance of a subgraph count (14.17)
-- statement:
--   Let $V$ be a finite set of $g$ nodes, $k \in \mathbb{N}$, and let $\mathrm{cls}(\omega, K)$ be the isomorphism class (in any type $\iota$) of the $k$-subgraph on the $k$-subset $K \subseteq V$ of a random digraph at outcome $\omega$, under a probability measure $\mu$, with every event $\{\mathrm{cls}(\cdot, K) = u\}$ measurable. Write $H_u$ for the number of $k$-subgraphs in class $u$ (`H`), $\bar p(u)$ for the average over all $k$-subsets $K$ of $P(\mathrm{cls}(K) = u)$ (`pbar`), and $\bar p_j(u, v)$ (formula 14.16) for the average, over the $\binom gk\binom{g-k}{k-j}\binom kj$ ordered pairs $(K, L)$ of $k$-subsets sharing $j$ nodes, of $P(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v)$ (`pbarj`). No independence between arcs is assumed. Then
--   $$\operatorname{Var}(H_u) = \binom gk\Big\{\bar p(u)\big(1 - \bar p(u)\big) + \sum_{j=0}^{k-1}\binom{g-k}{k-j}\binom kj\big[\bar p_j(u, u) - \bar p(u)^2\big]\Big\}.$$
--
--   _Role:_ formula (14.17), the main result of Holland and Leinhardt, as in Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L207-L227

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.variance_H [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    (u : ι) :
    Var[H k cls u; μ] = (Fintype.card V).choose k *
      (pbar μ k cls u * (1 - pbar μ k cls u) +
        ∑ j ∈ range k, ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
          (pbarj μ k cls j u u - pbar μ k cls u ^ 2)) := by sorry
