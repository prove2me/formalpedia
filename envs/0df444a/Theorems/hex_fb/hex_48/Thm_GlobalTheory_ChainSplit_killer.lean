-- Prove2me | Theorems.hex_fb.hex_48.Thm_GlobalTheory_ChainSplit_killer
-- name    : GlobalTheory.ChainSplit.killer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:33.353474+00:00
-- url     : https://prove2.me/theorems/fb48df98-6ca7-56ef-bb32-01692e062d0b
-- title:
--   Chain Split: killer
-- statement:
--   The Chain Split construction uses the killer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplit.lean#L31-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplit.lean#L31-L70

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplit
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
open GlobalTheory GlobalTheory.ChainSplit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [CommMonoid G]

theorem GlobalTheory.ChainSplit.killer (ρ : G →* Module.End ℂ V) (M : ℕ) (S : Fin (M + 1) → Submodule ℂ V)
    (c : Fin M → G → ℂ)
    (hstab : ∀ i : Fin (M + 1), ∀ v ∈ S i, ∀ g, ρ g v ∈ S i)
    (hstep : ∀ t : Fin M, ∀ v ∈ S t.succ, ∀ g, ρ g v - c t g • v ∈ S t.castSucc)
    (hdist : ∀ s t, s ≠ t → ∃ g, c s g ≠ c t g) (k : Fin M) :
    ∀ T : Finset (Fin M), k ∉ T → ∃ P : Module.End ℂ V, (∀ g, Commute P (ρ g)) ∧
      (∀ s ∈ T, ∀ x : V, (∀ g, ρ g x = c s g • x) → P x = 0) ∧
      ∃ K : ℂ, K ≠ 0 ∧ ∀ v ∈ S k.succ, P v - K • v ∈ S k.castSucc := by sorry
