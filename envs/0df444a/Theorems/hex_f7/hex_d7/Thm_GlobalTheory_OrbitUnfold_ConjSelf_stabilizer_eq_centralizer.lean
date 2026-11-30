-- Prove2me | Theorems.hex_f7.hex_d7.Thm_GlobalTheory_OrbitUnfold_ConjSelf_stabilizer_eq_centralizer
-- name    : GlobalTheory.OrbitUnfold.ConjSelf.stabilizer_eq_centralizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:38:29.123874+00:00
-- url     : https://prove2.me/theorems/f7d75142-8797-4e5c-9726-12994ea889aa
-- title:
--   Conj Self: stabilizer eq centralizer
-- statement:
--   The Conj Self construction uses the stabilizer eq centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L33-L47

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open GlobalTheory.OrbitUnfold.ConjSelf
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.OrbitUnfold.ConjSelf.stabilizer_eq_centralizer (γ : ConjSelf Γ) :
    MulAction.stabilizer Γ γ = Subgroup.centralizer {val γ} := by sorry
