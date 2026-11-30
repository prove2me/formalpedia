-- Prove2me | Theorems.hex_fa.hex_77.Thm_GlobalTheory_Eis_Conv_mem_rat
-- name    : GlobalTheory.Eis.Conv.mem_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:55.143648+00:00
-- url     : https://prove2.me/theorems/fa77e45f-dfac-52f7-b183-70fa38ae3a37
-- title:
--   Conv: mem rat
-- statement:
--   The Conv construction uses the mem rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L161-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L161-L169

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)

theorem GlobalTheory.Eis.Conv.mem_rat {g : GL ι A} : g ∈ (bc j).range ↔ ∀ a b, g.1 a b ∈ j.range := by sorry
