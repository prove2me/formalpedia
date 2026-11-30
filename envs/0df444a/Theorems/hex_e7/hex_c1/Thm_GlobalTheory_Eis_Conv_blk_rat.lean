-- Prove2me | Theorems.hex_e7.hex_c1.Thm_GlobalTheory_Eis_Conv_blk_rat
-- name    : GlobalTheory.Eis.Conv.blk_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:21.796492+00:00
-- url     : https://prove2.me/theorems/e7c1be5d-3d50-517b-8940-43c49d7de4e2
-- title:
--   Conv: blk rat
-- statement:
--   The Conv construction uses the blk rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L181-L182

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

theorem GlobalTheory.Eis.Conv.blk_rat {a d : GL n A} (ha : a ∈ (bc j).range) (hd : d ∈ (bc j).range) : blkGL e (a, d) ∈ (bc j).range := by sorry
