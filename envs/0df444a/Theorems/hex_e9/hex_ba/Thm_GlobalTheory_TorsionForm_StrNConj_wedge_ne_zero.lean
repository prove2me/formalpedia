-- Prove2me | Theorems.hex_e9.hex_ba.Thm_GlobalTheory_TorsionForm_StrNConj_wedge_ne_zero
-- name    : GlobalTheory.TorsionForm.StrNConj.wedge_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:14.401106+00:00
-- url     : https://prove2.me/theorems/e9ba633e-d6df-51e4-8780-3e9788932515
-- title:
--   Str NConj: wedge ne zero
-- statement:
--   The Str NConj construction uses the wedge ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L23-L28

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

theorem GlobalTheory.TorsionForm.StrNConj.wedge_ne_zero {m : ℕ} {k : Fin m} {w : Ext m} {T : Finset (Fin m)} (h : wedge k w T ≠ 0) :
    k ∈ T ∧ w (T.erase k) ≠ 0 := by sorry
