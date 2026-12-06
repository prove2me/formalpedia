-- Prove2me | Theorems.hex_e5.hex_6d.Thm_GlobalTheory_GaussQuot_quotMap_mul_conj_orthLift
-- name    : GlobalTheory.GaussQuot.quotMap_mul_conj_orthLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:17.100392+00:00
-- url     : https://prove2.me/theorems/e56da60c-cbb0-51c0-9896-f77b7ea57370
-- title:
--   Gauss Quot: quot Map mul conj orth Lift
-- statement:
--   The Gauss Quot construction uses the quot Map mul conj orth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormula.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormula.lean#L19-L23

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.GaussQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.GaussQuot.quotMap_mul_conj_orthLift (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) :
    quotMap m l * (orthLift H)ᴴᵀ = 1 := by sorry
