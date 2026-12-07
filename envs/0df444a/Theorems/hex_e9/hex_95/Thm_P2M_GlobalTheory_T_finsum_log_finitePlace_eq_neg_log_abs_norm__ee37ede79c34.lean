-- Prove2me | Theorems.hex_e9.hex_95.Thm_P2M_GlobalTheory_T_finsum_log_finitePlace_eq_neg_log_abs_norm__ee37ede79c34
-- name    : P2M_GlobalTheory_T_finsum_log_finitePlace_eq_neg_log_abs_norm__ee37ede79c34
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:58:12.676479+00:00
-- url     : https://prove2.me/theorems/e9958d07-9c24-5339-acc9-5a85af2a7498
-- title:
--   P2 M Global Theory T finsum log finite Place eq neg log abs norm  ee37ede79c34: P2 M Global Theory T finsum log finite Place eq neg log abs norm  ee37ede79c34
-- statement:
--   The P2 M Global Theory T finsum log finite Place eq neg log abs norm  ee37ede79c34 construction uses the P2 M Global Theory T finsum log finite Place eq neg log abs norm  ee37ede79c34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLogFinitePlaceEqNegLogAbsNormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLogFinitePlaceEqNegLogAbsNormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_15.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogFinitePlaceEqNegLogAbsNorm
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogFinitePlaceEqNegLogAbsNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finsum_log_finitePlace_eq_neg_log_abs_norm__ee37ede79c34 : ∀ (F : Type) [Field F] [NumberField F] (δ : F), δ ≠ 0 → ∑ᶠ q : FinitePlace F, Real.log (q δ) = -Real.log |((Algebra.norm ℚ δ : ℚ) : ℝ)| := by sorry

alias «GlobalTheory».«T».«finsum_log_finitePlace_eq_neg_log_abs_norm'» := P2M_GlobalTheory_T_finsum_log_finitePlace_eq_neg_log_abs_norm__ee37ede79c34
