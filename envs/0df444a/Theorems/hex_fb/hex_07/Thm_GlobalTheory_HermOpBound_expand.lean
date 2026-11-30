-- Prove2me | Theorems.hex_fb.hex_07.Thm_GlobalTheory_HermOpBound_expand
-- name    : GlobalTheory.HermOpBound.expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:49.910254+00:00
-- url     : https://prove2.me/theorems/fb071ebd-8846-59f9-8abc-f6f18d4dfb11
-- title:
--   Herm Op Bound: expand
-- statement:
--   The Herm Op Bound construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L15-L21

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound

theorem GlobalTheory.HermOpBound.expand {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u w : Fin n → ℂ) (s : ℂ) :
    star (u + s • w) ⬝ᵥ M *ᵥ (u + s • w)
      = star u ⬝ᵥ M *ᵥ u + s * (star u ⬝ᵥ M *ᵥ w) + star s * (star w ⬝ᵥ M *ᵥ u)
        + star s * s * (star w ⬝ᵥ M *ᵥ w) := by sorry
