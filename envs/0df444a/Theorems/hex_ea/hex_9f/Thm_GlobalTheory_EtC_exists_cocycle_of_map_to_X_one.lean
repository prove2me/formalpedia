-- Prove2me | Theorems.hex_ea.hex_9f.Thm_GlobalTheory_EtC_exists_cocycle_of_map_to_X_one
-- name    : GlobalTheory.EtC.exists_cocycle_of_map_to_X_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:10:15.441957+00:00
-- url     : https://prove2.me/theorems/ea9f4705-8b3f-4c5c-9344-1b2ed5b167aa
-- title:
--   Et C: exists cocycle of map to X one
-- statement:
--   The Et C construction uses the exists cocycle of map to X one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleOfMapToDegreeOneTerm.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleOfMapToDegreeOneTerm.lean#L7-L13

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleOfMapToDegreeOneTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.exists_cocycle_of_map_to_X_one :
    ∀ (C : Shv ℤ) (I : Cx ℤ) (ψ : C ⟶ I.X 1), ψ ≫ I.d 1 2 = 0 →
      ∃ w : Cocycle (sgl C) I 1, sglι C ≫ w.1.v 0 1 (zero_add 1) = ψ := by sorry
