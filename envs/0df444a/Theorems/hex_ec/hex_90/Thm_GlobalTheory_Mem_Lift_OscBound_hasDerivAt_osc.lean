-- Prove2me | Theorems.hex_ec.hex_90.Thm_GlobalTheory_Mem_Lift_OscBound_hasDerivAt_osc
-- name    : GlobalTheory.Mem.Lift.OscBound.hasDerivAt_osc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:39:18.088612+00:00
-- url     : https://prove2.me/theorems/ec900f1e-1f02-5fac-bed2-9b3af0e61c35
-- title:
--   Osc Bound: has Deriv At osc
-- statement:
--   The Osc Bound construction uses the has Deriv At osc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOscillatorActionUnitaryPolynomialBound.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOscillatorActionUnitaryPolynomialBound.lean#L57-L71

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_Mem_Lift_OscDeriv_hasDerivAt_osc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {G : Type} [Group G] {k : G →* (V →L[ℝ] V)} {c : G → ℂ}

theorem GlobalTheory.Mem.Lift.OscBound.hasDerivAt_osc (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ)
    (hk : ∀ g x y, omJ J (k g x) (k g y) = omJ J x y) (hc : c 1 = 1) (γ : ℝ → G) (hγ : γ 0 = 1) (X : V →L[ℝ] V)
    (hX : HasDerivAt (fun t => k (γ t)) X 0) (hcγ : DifferentiableAt ℝ (fun t => c (γ t)) 0)
    {κ : Type} [Fintype κ] (a : κ → ℂ) (p q : κ → V) (hq : IsQuadOf (omJ J) X a p q) :
    ∃ lam : ℂ, ∀ f, Sm ρ f → HasDerivAt (fun t => osc h hk c (γ t) f) (quad ρ a p q f + lam • f) 0 := by sorry
