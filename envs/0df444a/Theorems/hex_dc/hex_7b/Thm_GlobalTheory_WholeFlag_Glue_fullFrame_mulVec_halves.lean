-- Prove2me | Theorems.hex_dc.hex_7b.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_mulVec_halves
-- name    : GlobalTheory.WholeFlag.Glue.fullFrame_mulVec_halves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:53.081339+00:00
-- url     : https://prove2.me/theorems/dc7b99fc-dc97-5383-8d3b-e732294fa2b0
-- title:
--   Glue: full Frame mul Vec halves
-- statement:
--   The Glue construction uses the full Frame mul Vec halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetNeZero.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetNeZero.lean#L30-L38

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetNeZero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.fullFrame_mulVec_halves {κ : Type} [Field κ] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) κ)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) κ) (Lft : Matrix (Fin g) (Fin (g + g)) κ) (v : Fin (g + g) → κ) :
    fullFrame U J Lft *ᵥ v = U *ᵥ (fun k => v (Fin.castAdd g k)) +
      (J⁻¹ * Lft.transpose * antiDiag κ g) *ᵥ (fun k => v (Fin.natAdd g k)) := by sorry
