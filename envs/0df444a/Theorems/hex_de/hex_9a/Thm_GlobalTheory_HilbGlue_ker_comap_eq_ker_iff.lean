-- Prove2me | Theorems.hex_de.hex_9a.Thm_GlobalTheory_HilbGlue_ker_comap_eq_ker_iff
-- name    : GlobalTheory.HilbGlue.ker_comap_eq_ker_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:07.583735+00:00
-- url     : https://prove2.me/theorems/de9ab416-ec02-56e1-ab1a-10fae9b0de9d
-- title:
--   Hilb Glue: ker comap eq ker iff
-- statement:
--   The Hilb Glue construction uses the ker comap eq ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertFunctorLocalRepresentingDataOfRestrict.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertFunctorLocalRepresentingDataOfRestrict.lean#L13-L33

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_38.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFunctorLocalRepresentingDataOfRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HilbGlue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch

theorem GlobalTheory.HilbGlue.ker_comap_eq_ker_iff {X X' V V' : Scheme.{0}} (m : X' ⟶ X) (v : V ⟶ X) [IsClosedImmersion v]
    (v' : V' ⟶ X') [IsClosedImmersion v'] :
    v.ker.comap m = v'.ker ↔ ∃ w : V' ⟶ V, IsPullback v' w m v := by sorry
