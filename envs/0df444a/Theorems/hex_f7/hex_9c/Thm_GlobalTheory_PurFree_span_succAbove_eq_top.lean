-- Prove2me | Theorems.hex_f7.hex_9c.Thm_GlobalTheory_PurFree_span_succAbove_eq_top
-- name    : GlobalTheory.PurFree.span_succAbove_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:49.889636+00:00
-- url     : https://prove2.me/theorems/f79c91d1-5cc1-49a8-a3bf-d9f76030e9d4
-- title:
--   Pur Free: span succ Above eq top
-- statement:
--   The Pur Free construction uses the span succ Above eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfIsIntegrallyClosed.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfIsIntegrallyClosed.lean#L9-L29

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree

theorem GlobalTheory.PurFree.span_succAbove_eq_top {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}
    (e : Fin (k + 1) → M) (he : Submodule.span R (Set.range e) = ⊤) (a : Fin (k + 1) → R)
    (ha : ∑ i, a i • e i = 0) (j : Fin (k + 1)) (hj : IsUnit (a j)) :
    Submodule.span R (Set.range (e ∘ j.succAbove)) = ⊤ := by sorry
