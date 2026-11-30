-- Prove2me | Theorems.hex_ec.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gU_apply__d3efb0642b9c
-- name    : P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gU_apply__d3efb0642b9c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:41.651257+00:00
-- url     : https://prove2.me/theorems/ecd26f90-6c95-5854-8aef-409324dd658e
-- title:
--   P2 M Global Theory Companion Theory Null Fr Cover Step mul g U apply  d3efb0642b9c: P2 M Global Theory Companion Theory Null Fr Cover Step mul g U apply  d3efb0642b9c
-- statement:
--   The P2 M Global Theory Companion Theory Null Fr Cover Step mul g U apply  d3efb0642b9c construction uses the P2 M Global Theory Companion Theory Null Fr Cover Step mul g U apply  d3efb0642b9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L30-L40

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.CoverStep
variable {A : Type} [CommRing A] {a r t : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gU_apply__d3efb0642b9c {m : ℕ} (M : Fx A m t) (i : Fin t) (d : Fin t → A) (p : Fin m) (j : Fin t) :
    (M * gU i d) p j = M p j + if j = i then ∑ k, d k * M p k else 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«NullFr».«CoverStep».«mul_gU_apply'» := P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gU_apply__d3efb0642b9c
