-- Prove2me | Theorems.hex_fb.hex_db.Thm_GlobalTheory_SplitField_mapRep_mapRep
-- name    : GlobalTheory.SplitField.mapRep_mapRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:55:57.616443+00:00
-- url     : https://prove2.me/theorems/fbdbb6eb-0e4b-5803-8309-6b9d5c78d9f6
-- title:
--   Split Field: map Rep map Rep
-- statement:
--   The Split Field construction uses the map Rep map Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L16-L19

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.mapRep_mapRep {Γ A B C : Type} [Group Γ] [CommRing A] [CommRing B] [CommRing C] {a : ℕ} (f : A →+* B) (g : B →+* C) (ρ : Γ →* GL (Fin a) A) : mapRep g (mapRep f ρ) = mapRep (g.comp f) ρ := by sorry
