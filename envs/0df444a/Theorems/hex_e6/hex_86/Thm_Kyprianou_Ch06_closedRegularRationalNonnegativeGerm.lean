-- Prove2me | Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
-- name    : Kyprianou.Ch06.closedRegularRationalNonnegativeGerm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:29:59.55859+00:00
-- url     : https://prove2.me/theorems/e6860ce5-d3f1-51f7-ae1e-9e994c1ebc95
-- title:
--   Closed upward regularity gives a measurable nonnegative right germ
-- statement:
--   Closed upward regularity implies almost sure membership in the measurable set of paths with nonnegative values at arbitrarily small positive rational times. Open regularity gives this by right continuity; otherwise the compound Poisson zero marginal bound gives it.
-- source:
--   Kyprianou (2006), Corollary 6.6 and Theorem 6.10, inverse-clock record capture.

import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
import Theorems.hex_9f.hex_6f.Thm_Kyprianou_Ch06_openRegularAlmostSure
import Theorems.hex_c6.hex_c4.Thm_Kyprianou_Ch06_compoundPoissonZeroMarginalLowerBound
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem closedRegularRationalNonnegativeGerm {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (hreg : IsRegularFor P X 0 (Ici 0)) :
    let G : Set (NNReal → ℝ) := {f | ∀ d : ℚ, 0 < d →
      ∃ q : ℚ, 0 < q ∧ q < d ∧ 0 ≤ f (Real.toNNReal (q:ℝ))}
    MeasurableSet G ∧ ∀ᵐ w ∂P, (fun t => X t w) ∈ G := by
  sorry
end Kyprianou.Ch06
