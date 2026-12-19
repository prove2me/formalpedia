-- Prove2me | Theorems.hex_eb.hex_54.Thm_primeGaps168_six_factor_weight
-- name    : primeGaps168_six_factor_weight
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:14:08.655808+00:00
-- url     : https://prove2.me/theorems/eb541845-b37a-5b6c-867e-b1c6a7bd9f1a
-- title:
--   A six-factor weight bound for row 11 of PrimeGaps168
-- statement:
--   Let $S=\{0,1,2,3,4,5\}$ with distinguished element $5$. Suppose $g$ assigns real weights to subsets of $S$. For sizes $0,1,2,3$ respectively, assume the weights belong to
--   $$\{1\},\quad [-1,-0.05],\quad [0.49,1],\quad [-3.204,0].$$
--   All larger subsets have weight zero. Let $N$ count ordered partitions of $S$ into three nonempty blocks of size at most three, such that no triple contains $5$ and some singleton omits $5$. Prove
--   $$\left|\sum_{D\subseteq S}g(D)+\frac{1.213}{6}N\right|\le 40.$$
--   This bounds the signed weight in the six-factor integral of row 11 once its support and individual charge bounds have been established.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=11, j=4, N=6), https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48. Related support lemma https://prove2.me/theorems/f5e2bb34-2e21-588a-8785-8d6dd682eeab

import Mathlib
open Finset

theorem primeGaps168_six_factor_weight (g : Finset (Fin 6) → ℝ)
    (hg : ∀ D,
      (if D.card = 0 then 1 else if D.card = 1 then -1 else
        if D.card = 2 then 0.49 else if D.card = 3 then -3.204 else 0) ≤ g D ∧
      g D ≤ (if D.card = 0 ∨ D.card = 2 then 1 else if D.card = 1 then -0.05 else 0)) :
  let hit (U V Z : Finset (Fin 6)) : ℕ :=
    if 0 < U.card ∧ 0 < V.card ∧ 0 < Z.card ∧
      (U.card < 3 ∨ U.card = 3 ∧ 5 ∉ U) ∧
      (V.card < 3 ∨ V.card = 3 ∧ 5 ∉ V) ∧
      (Z.card < 3 ∨ Z.card = 3 ∧ 5 ∉ Z) ∧
      ((U.card ≤ 1 ∧ 5 ∉ U) ∨ (V.card ≤ 1 ∧ 5 ∉ V) ∨ (Z.card ≤ 1 ∧ 5 ∉ Z))
    then 1 else 0
  |(∑ D ∈ univ.powerset, g D) + (∑ U ∈ (univ : Finset (Fin 6)).powerset,
    ∑ V ∈ (univ \ U).powerset, (hit U V ((univ \ U) \ V) : ℝ)) * (1.213/6)| ≤ 40 := by sorry
