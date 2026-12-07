-- Prove2me | Theorems.hex_e2.hex_fc.Thm_Kyprianou_Ch10_Levy_brownian_uniforms_iid_indep_prm
-- name    : Kyprianou.Ch10.Levy.brownian_uniforms_iid_indep_prm
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T15:52:32.199683+00:00
-- url     : https://prove2.me/theorems/e2fc800b-4335-5e6b-bcfb-9551fd094b4e
-- title:
--   Brownian uniforms are i.i.d. Uniform(0,1), independent of the PRM (O2 U2)
-- statement:
--   Let B be a Brownian motion and N a Poisson random measure on a probability space, with the Brownian path sigma-algebra independent of the PRM evaluation sigma-algebra (hBN). Then there are measurable functions U n, jointly independent, each Uniform(0,1), whose generated sigma-algebra is independent of the PRM sigma-algebra. These are the probability integral transforms of the Brownian unit increments.
-- source:
--   Ch10 Build 11 Phase 2 step 2 (O2 U2), falsify-first PASS in phase2/o2/falsify_o2b.py (U2: KS p 0.07-0.67, max |corr(U,Kpos)| 0.004).

import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.brownian_uniforms_iid_indep_prm
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    (hBN : ProbabilityTheory.Indep
      (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ U : ℕ → Ω₀ → ℝ,
      (∀ n, Measurable (U n)) ∧
      ProbabilityTheory.iIndepFun U P ∧
      (∀ n, ProbabilityTheory.HasLaw (U n)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) P) ∧
      ProbabilityTheory.Indep
        (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by sorry
