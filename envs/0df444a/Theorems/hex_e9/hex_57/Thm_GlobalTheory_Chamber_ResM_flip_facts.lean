-- Prove2me | Theorems.hex_e9.hex_57.Thm_GlobalTheory_Chamber_ResM_flip_facts
-- name    : GlobalTheory.Chamber.ResM.flip_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:43.500918+00:00
-- url     : https://prove2.me/theorems/e957ade4-4f2a-46f3-83a7-8310e5543c4f
-- title:
--   Res M: flip facts
-- statement:
--   The Res M construction uses the flip facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZero.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZero.lean#L76-L90

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}

theorem GlobalTheory.Chamber.ResM.flip_facts {𝔞 : Submodule ℝ (A0 k)} {Q P : Finset (SV k)} (hP : P ∈ parP 𝔞 Q) {u : SV k} (hu : u ∈ P \ Q) :
    insert (flipOf (P.erase u) u) (P.erase u) ∈ parP 𝔞 Q ∧
      flipOf (P.erase u) u ∈ insert (flipOf (P.erase u) u) (P.erase u) \ Q ∧
      rt (insert (flipOf (P.erase u) u) (P.erase u)) (flipOf (P.erase u) u) = - rt P u ∧
      (insert (flipOf (P.erase u) u) (P.erase u)).erase (flipOf (P.erase u) u) = P.erase u ∧
      flipOf (P.erase u) u ≠ u ∧ flipOf (P.erase u) (flipOf (P.erase u) u) = u := by sorry
