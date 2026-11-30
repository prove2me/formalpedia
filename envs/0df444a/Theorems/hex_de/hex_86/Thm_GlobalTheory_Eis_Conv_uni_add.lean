-- Prove2me | Theorems.hex_de.hex_86.Thm_GlobalTheory_Eis_Conv_uni_add
-- name    : GlobalTheory.Eis.Conv.uni_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:17.050377+00:00
-- url     : https://prove2.me/theorems/de869a6a-f7c5-502f-8703-a84f7f705dd2
-- title:
--   Conv: uni add
-- statement:
--   The Conv construction uses the uni add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L22-L23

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
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)

theorem GlobalTheory.Eis.Conv.uni_add (S T : Matrix n n A) : uni e (S + T) = uni e S * uni e T := by sorry
