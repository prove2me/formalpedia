-- Prove2me | Theorems.hex_e4.hex_11.Thm_GlobalTheory_UnitaryClasses_BaseChangeSign_hform_eq_mat
-- name    : GlobalTheory.UnitaryClasses.BaseChangeSign.hform_eq_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:43.229267+00:00
-- url     : https://prove2.me/theorems/e411360f-84ac-5aab-90e5-fe1c074dc56d
-- title:
--   Base Change Sign: hform eq mat
-- statement:
--   The Base Change Sign construction uses the hform eq mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean#L14-L17

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses GlobalTheory.UnitaryClasses.BaseChangeSign
variable {L : Type} [Field L] (τ : L →+* L) {n : ℕ}

theorem GlobalTheory.UnitaryClasses.BaseChangeSign.hform_eq_mat (J : Matrix (Fin n) (Fin n) L) {ι : Type} [Fintype ι] (f : ι → Fin n → L) (i j : ι) :
    hform τ J (f i) (f j) = (cT τ (Matrix.of fun r i => f i r) * J * Matrix.of fun r i => f i r) i j := by sorry
