-- Prove2me | Theorems.hex_f2.hex_07.Thm_GlobalTheory_HCF_FormsSub_isAutForm_zero
-- name    : GlobalTheory.HCF.FormsSub.isAutForm_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:05:26.077269+00:00
-- url     : https://prove2.me/theorems/f2074dd7-c2f0-5bce-b31c-ae53509cbc98
-- title:
--   Forms Sub: is Aut Form zero
-- statement:
--   The Forms Sub construction uses the is Aut Form zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFiniteFormsGLSingleCharSpanMem.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFiniteFormsGLSingleCharSpanMem.lean#L13-L26

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.FormsSub
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCF.FormsSub.isAutForm_zero : IsAutForm (0 : Sm E a) := by sorry
