-- Prove2me | Theorems.hex_f4.hex_96.Thm_GlobalTheory_TorsionForm_StrNConj_strN_fibMat_conj
-- name    : GlobalTheory.TorsionForm.StrNConj.strN_fibMat_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:09.20882+00:00
-- url     : https://prove2.me/theorems/f49664a7-09da-5435-922b-1c261e622391
-- title:
--   Str NConj: str N fib Mat conj
-- statement:
--   The Str NConj construction uses the str N fib Mat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L296-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L296-L339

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

theorem GlobalTheory.TorsionForm.StrNConj.strN_fibMat_conj {n g : ℕ} (a a' : Matrix (Fin g) (Fin g) ℂ) (h : a' * a = 1)
    (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    strN (m := n + n) (extMap (fibMat n a) ∘L K ∘L extMap (fibMat n a')) = strN (m := n + n) K := by sorry
