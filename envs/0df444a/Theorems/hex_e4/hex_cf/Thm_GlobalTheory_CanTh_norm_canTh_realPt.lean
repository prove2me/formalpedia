-- Prove2me | Theorems.hex_e4.hex_cf.Thm_GlobalTheory_CanTh_norm_canTh_realPt
-- name    : GlobalTheory.CanTh.norm_canTh_realPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:12.66135+00:00
-- url     : https://prove2.me/theorems/e4cf31e4-b5db-53ff-b0fe-ff447891e371
-- title:
--   Can Th: norm can Th real Pt
-- statement:
--   The Can Th construction uses the norm can Th real Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L2CanThEqInvSqrtTwoPowMulDetIm.lean#L59-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L2CanThEqInvSqrtTwoPowMulDetIm.lean#L59-L87

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.CanTh.norm_canTh_realPt (hp : (τ.map Complex.im).PosDef) (a b : Fin g → ℝ)
    (p : Fin g ⊕ Fin g → ℝ) :
    ‖canTh τ a b (realPt τ p)‖ ^ 2 *
        Real.exp (-π * (hermForm (imInv τ) (realPt τ p) (realPt τ p)).re) =
      ‖thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (realPt τ p)‖ ^ 2 *
        Real.exp (-2 * π * ((fun i => p (.inr i)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun i => p (.inr i))) := by sorry
