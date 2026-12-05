-- Prove2me | Theorems.hex_ff.hex_9e.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_lower_restart_factor
-- name    : Kyprianou.Ch08.StageB.p2m810_inf_cycle_lower_restart_factor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T15:06:13.049238+00:00
-- url     : https://prove2.me/theorems/ff9e45ce-98e3-5a9e-a605-5ec6d476c583
-- title:
--   Lower-clock restart factor for infimum-reflected exit
-- statement:
--   On paths where the lower passage of the shifted spectrally negative process occurs strictly before the upper passage, restart the process at that lower passage. The expected discounted fresh infimum-reflected exit reward factors into the discounted lower-first passage expectation times the ordinary fresh reflected-exit expectation. The statement also supplies integrability of the lower-first reward so it can be combined with the upper-first branch in the parent theorem.
-- source:
--   Source-faithful lower-first strong Markov component of Kyprianou (2006), Chapter 8, Theorem 8.10; precise parent bridge is the lower branch of p2m810_inf_cycle_regeneration (5878ce18-3aa5-48f4-8d02-516de4ccd7fc).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB
/-- Strong Markov factorization of the fresh infimum-reflected exit reward on the strict lower-first event. -/
theorem p2m810_inf_cycle_lower_restart_factor :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x ≤ a →
      ∀ ε b : ℝ, 0 < ε → 0 < b → x ≤ b →
      let lower := fun ω =>
        let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
        let v := tauMinus (shifted D.X (x+ε)) 0 ω
        let r : ℝ≥0 := match v with
          | ⊤ => 0
          | (s : ℝ≥0) => s
        if v < u then
          discountedAt q v *
            discountedAt q (reflectedInfExit
              (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
        else 0
      Integrable lower P ∧
      (∫ ω, lower ω ∂P) =
        downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
          (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by
  sorry
end Kyprianou.Ch08.StageB
