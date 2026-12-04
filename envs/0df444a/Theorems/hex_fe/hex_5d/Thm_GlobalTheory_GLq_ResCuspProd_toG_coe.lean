-- Prove2me | Theorems.hex_fe.hex_5d.Thm_GlobalTheory_GLq_ResCuspProd_toG_coe
-- name    : GlobalTheory.GLq.ResCuspProd.toG_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:27:36.984923+00:00
-- url     : https://prove2.me/theorems/fe5dc98a-c8f4-543c-836f-1d89fb132493
-- title:
--   Res Cusp Prod: to G coe
-- statement:
--   The Res Cusp Prod construction uses the to G coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L16-L19

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
import Theorems.hex_73.hex_ee.Thm_GlobalTheory_GLm_Cell_toG_coe
import Theorems.hex_cc.hex_f9.Thm_GlobalTheory_GLm_Recip_toG_coe
import Theorems.hex_c1.hex_2a.Thm_GlobalTheory_GLq_Model_toG_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.ResCuspProd.toG_coe {n : ℕ} (x : Gn g n) : toG (x : Mt g n) = x := by sorry
