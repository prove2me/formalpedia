-- Prove2me | Theorems.hex_fd.hex_db.Thm_GlobalTheory_BrCompare_rE_emb
-- name    : GlobalTheory.BrCompare.rE_emb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:36:57.369274+00:00
-- url     : https://prove2.me/theorems/fddb3568-3cc7-5ba1-ab9b-cee33ee0c5f7
-- title:
--   Br Compare: r E emb
-- statement:
--   The Br Compare construction uses the r E emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDeterminantFirstRowsMemBmW.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDeterminantFirstRowsMemBmW.lean#L100-L109

import Mathlib
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_74.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K]

theorem GlobalTheory.BrCompare.rE_emb (n : ℕ) (i j : Fin n) (f : MvPolynomial (Fin n × Fin n) K) :
    rE K n n i j (emb K n f) = emb K n (rowE K n n i j f) := by sorry
