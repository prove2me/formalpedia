-- Prove2me | Theorems.hex_dc.hex_d7.Thm_GlobalTheory_T_fiber_conjugation_strip_invariant
-- name    : GlobalTheory.T.fiber_conjugation_strip_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:13.890148+00:00
-- url     : https://prove2.me/theorems/dcd75fba-b75f-514e-a487-901946c741da
-- title:
--   T: fiber conjugation strip invariant
-- statement:
--   The T construction uses the fiber conjugation strip invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_81.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariantStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fiber_conjugation_strip_invariant : ∀ {n g : ℕ} (a a' : Matrix (Fin g) (Fin g) ℂ), a' * a = 1 → ∀ K : Ext (n + n + g) →L[ℂ] Ext (n + n + g), strN (m := n + n) (extMap (fibMat n a) ∘L K ∘L extMap (fibMat n a')) = strN (m := n + n) K := by sorry
