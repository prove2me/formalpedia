-- Prove2me | Theorems.hex_fa.hex_bf.Thm_LoeffenRenaud2010_Bridges_analytic_renewal_scale_candidate
-- name    : LoeffenRenaud2010.Bridges.analytic_renewal_scale_candidate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:51:19.448125+00:00
-- url     : https://prove2.me/theorems/fabf57c7-5506-5d9b-85a8-b887d74d09e3
-- title:
--   The finite-activity renewal series supplies an analytic scale candidate
-- statement:
--   The candidate is continuous, nondecreasing, and differentiable with a log-convex derivative, with the geometric Laplace transform whenever it converges.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.analytic_renewal_scale_candidate (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x ≥ (0 : ℝ), 0 ≤ f x)
    (hm : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
       IntegrableOn (fun x => Real.exp (-l*x)*f x) (Ioi 0)) :
    let W := fun x => (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x)/c
    ContinuousOn W (Ici 0) ∧ MonotoneOn W (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ W x) ∧
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) ∧
    (∀ θ > 0, IntegrableOn (fun x => Real.exp (-θ*x)*f x) (Ioi 0) →
      (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*f x) < 1 →
      IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*W x) =
        (c*θ*(1-(∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*f x)))⁻¹) := by
  sorry
