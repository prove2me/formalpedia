-- Prove2me | Theorems.hex_dc.hex_ba.Thm_Kyprianou_Ch07_Bridges_fellerNonnegativeIIDNormalisedStrongLaw
-- name    : Kyprianou.Ch07.Bridges.fellerNonnegativeIIDNormalisedStrongLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:18:31.85025+00:00
-- url     : https://prove2.me/theorems/dcba91eb-1f46-51bd-b26d-978e99324490
-- title:
--   Feller nonnegative IID strong law for superlinear norming
-- statement:
--   Truncate and normalise each mark. The proved Feller estimates imply summable variances and vanishing scaled truncated expectations. The independent centred series converges by the proved variance-series theorem; Kronecker and Cesàro give zero for the normalised truncated partial sums. First Borel–Cantelli makes the discarded terms a finite modification, which preserves the limit.
-- source:
--   Feller (1946), Theorem 2; used by Kesten (1970), Theorem 5.

import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.fellerNonnegativeIIDNormalisedStrongLaw {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Nat → Omega → Real) (hm : ∀ n,Measurable (W n))
    (hi : iIndepFun W P) (hId : ∀ n,P.map (W n)=P.map (W 0))
    (hNon : ∀ n w,0 ≤ W n w)
    (a : Nat → Real) (ha : ∀ n,0 < a n) (hMono : Monotone a)
    (hr : Monotone (fun n => a n/((n:Real)+1))) (hat : Tendsto a atTop atTop)
    (hRate : Tendsto (fun n => a n/((n:Real)+1)) atTop atTop)
    (hTail : (∑' n : Nat,P {w | a n < W n w}) < ⊤) :
    ∀ᵐ w ∂P,Tendsto (fun n => (∑ i ∈ Finset.range n,W i w)/a n) atTop (nhds 0) := by
  sorry
