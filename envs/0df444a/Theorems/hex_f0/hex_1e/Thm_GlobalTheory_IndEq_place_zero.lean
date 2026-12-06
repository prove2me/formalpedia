-- Prove2me | Theorems.hex_f0.hex_1e.Thm_GlobalTheory_IndEq_place_zero
-- name    : GlobalTheory.IndEq.place_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:06.226284+00:00
-- url     : https://prove2.me/theorems/f01e93de-9c90-5ce3-a22f-1a0b5cd508e5
-- title:
--   Ind Eq: place zero
-- statement:
--   The Ind Eq construction uses the place zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L14-L16

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndEq.place_zero (b : Fin 2 → ℕ) (i : Fin (b 0)) :
    pairPlace b rfl ⟨0, i⟩ = finSumFinEquiv (Sum.inl i : Fin (b 0) ⊕ Fin (b 1)) := by sorry
