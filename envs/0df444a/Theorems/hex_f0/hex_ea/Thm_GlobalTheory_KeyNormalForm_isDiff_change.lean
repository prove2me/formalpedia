-- Prove2me | Theorems.hex_f0.hex_ea.Thm_GlobalTheory_KeyNormalForm_isDiff_change
-- name    : GlobalTheory.KeyNormalForm.isDiff_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:50:17.37415+00:00
-- url     : https://prove2.me/theorems/f0ea1816-e390-52c0-adaf-0bc7ec656833
-- title:
--   Key Normal Form: is Diff change
-- statement:
--   The Key Normal Form construction uses the is Diff change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormOfParts.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormOfParts.lean#L167-L172

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.KeyNormalForm
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
  (φ : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) (Q : (Fin g → ℂ) → ℂ) (hQ : Differentiable ℂ Q)

theorem GlobalTheory.KeyNormalForm.isDiff_change {w : Fin g → ℂ} {v : epsR ℂ ⟶ A} (h : u.IsDiff (φ w) v) :
    (change u φ Q hQ).IsDiff w v := by sorry
