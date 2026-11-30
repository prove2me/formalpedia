-- Prove2me | Theorems.hex_ed.hex_35.Thm_GlobalTheory_LocAcyc_torsorsTrivial_iff
-- name    : GlobalTheory.LocAcyc.torsorsTrivial_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:43:38.639171+00:00
-- url     : https://prove2.me/theorems/ed350e1b-7185-501f-9429-df0428e8c762
-- title:
--   Loc Acyc: torsors Trivial iff
-- statement:
--   The Loc Acyc construction uses the torsors Trivial iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorsTrivialIff.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorsTrivialIff.lean#L17-L25

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.LocAcyc

theorem GlobalTheory.LocAcyc.torsorsTrivial_iff (B : Type) [CommRing B] (q : ℕ) :
    TorsorsTrivial B q ↔ ∀ (D : Type) [CommRing D] [Algebra B D]
      (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)), IsZModTorsor B D q act →
        Nonempty (D →ₐ[B] B) := by sorry
