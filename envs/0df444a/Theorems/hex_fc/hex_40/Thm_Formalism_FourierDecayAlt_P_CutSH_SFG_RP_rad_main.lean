-- Prove2me | Theorems.hex_fc.hex_40.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_rad_main
-- name    : Formalism.FourierDecayAlt.P.CutSH.SFG.RP.rad_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:28.036003+00:00
-- url     : https://prove2.me/theorems/fc40cc40-4f0c-591f-910f-c2a945789a3c
-- title:
--   RP: rad main
-- statement:
--   The RP construction uses the rad main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGRadProper.lean#L142-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGRadProper.lean#L142-L248

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.CutSH.SFG.RP.rad_main (t : ℂ) (γ : B.Mat k ρ) (x x' : U.RC k 1 ρ) {R δ : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (ht : δ ≤ ‖t‖)
    (hQ : ∀ p q, ‖((U.Rn k 1 ρ x)⁻¹ * U.mMap k 1 ρ (Matrix.of fun _ _ => t) γ * U.Rn k 1 ρ x') p q‖ ≤ R) :
    (∀ v, ‖cy x v‖ ≤ R / δ) ∧
      |dy x| ≤ R / δ + ((2 * ρ + k + 1 : ℕ) : ℝ) * ((((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ)) * (R / δ)) / 2 ∧
      (∀ v, ‖cy x' v‖ ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ)) ∧
      |dy x'| ≤ R / δ + ((2 * ρ + k + 1 : ℕ) : ℝ) * ((R / δ) * (((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ))) / 2 ∧
      ∀ i j, ‖γ i j‖ ≤ R + R / δ * R := by sorry
