-- Prove2me | Theorems.hex_f6.hex_4f.Thm_KidneyCore_lemma_9
-- name    : KidneyCore.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:25.669541+00:00
-- url     : https://prove2.me/theorems/f64fafb9-f0a1-585f-b7c3-ee182333ff7b
-- title:
--   Lemma 9 — aggregate-pattern rounding on $R_h$
-- statement:
--   If $R_h$ holds for a representative system and $P$ is the number of augmented two- and three-cycle patterns counted up to cyclic rotation, every feasible fractional three-cycle exchange has an integral exchange using only original vertices whose total positive organization-utility deficit from the floored fractional targets is at most $9Ph$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 9

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_d3.hex_0c.Def_KidneyCore_RandomCompatibilityModel_Rh

namespace KidneyCore

/-- Lemma 9, arXiv:2602.10725v2, p. 43: on `R_h`, every fractional three-cycle exchange has an
original-pool integral rounding with aggregate positive deficit at most `9Ph`. -/
theorem lemma_9 {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [DecidableEq V] [Finite Φ]
    [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)
    (ω : Ω) (h P : ℕ) (hbound : M.cycleBound = 3)
    (R : Set (AugmentedPattern M)) (hR : IsPatternRepresentatives M R)
    (hP : R.encard = P)
    (hRh : M.Rh R ω h) (y : FractionalExchange (M.economyAt ω).graph)
    (hy : y.IsFeasible) :
    ∃ X : Exchange (M.economyAt ω).graph,
      aggregateDeficit (M.economyAt ω) (y.utilityFloor (M.economyAt ω)) X ≤ 9 * P * h := by sorry

end KidneyCore
