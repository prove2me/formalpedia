-- Prove2me | Theorems.hex_fe.hex_83.Thm_GlobalTheory_IotaDet_lieRank_eq_finrank
-- name    : GlobalTheory.IotaDet.lieRank_eq_finrank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:53.634069+00:00
-- url     : https://prove2.me/theorems/fe83c9d4-bd57-5cef-9ab0-546383a96418
-- title:
--   Iota Det: lie Rank eq finrank
-- statement:
--   The Iota Det construction uses the lie Rank eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L166-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L166-L218

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.lieRank_eq_finrank : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p) (h : ℕ) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (D : GlobalTheory.Sandwich.Datum ε h Λ)
      (τ : Λ →+* O),
      D.lieRank τ = Module.finrank C ↥(LinearMap.range (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D) ⊓
        GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.eig C (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D) τ) := by sorry
