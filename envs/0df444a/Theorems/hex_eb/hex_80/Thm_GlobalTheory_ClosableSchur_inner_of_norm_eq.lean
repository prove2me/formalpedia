-- Prove2me | Theorems.hex_eb.hex_80.Thm_GlobalTheory_ClosableSchur_inner_of_norm_eq
-- name    : GlobalTheory.ClosableSchur.inner_of_norm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:00.851081+00:00
-- url     : https://prove2.me/theorems/eb8088ed-57fd-5202-9662-b84885d5e6a8
-- title:
--   Closable Schur: inner of norm eq
-- statement:
--   The Closable Schur construction uses the inner of norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerOfNormEq.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerOfNormEq.lean#L10-L13

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.ClosableSchur.inner_of_norm_eq (R : H →L[ℂ] H) (hR : ∀ v, ‖R v‖ = ‖v‖) (v w : H) :
    ⟪R v, R w⟫_ℂ = ⟪v, w⟫_ℂ := by sorry
