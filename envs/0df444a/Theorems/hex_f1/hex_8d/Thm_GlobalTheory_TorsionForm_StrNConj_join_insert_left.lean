-- Prove2me | Theorems.hex_f1.hex_8d.Thm_GlobalTheory_TorsionForm_StrNConj_join_insert_left
-- name    : GlobalTheory.TorsionForm.StrNConj.join_insert_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:43.666416+00:00
-- url     : https://prove2.me/theorems/f18d2771-e477-4f48-99ff-f6d82707bee0
-- title:
--   Str NConj: join insert left
-- statement:
--   The Str NConj construction uses the join insert left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L108-L110

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {m g : ℕ}

theorem GlobalTheory.TorsionForm.StrNConj.join_insert_left (s : Fin m) (S : Finset (Fin m)) (I : Finset (Fin g)) :
    join (insert s S) I = insert (Fin.castAdd g s) (join S I) := by sorry
