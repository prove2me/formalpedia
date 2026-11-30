-- Prove2me | Theorems.hex_f7.hex_73.Thm_GlobalTheory_Published_GrothendieckDeformation_at_dualNumber
-- name    : GlobalTheory.Published.GrothendieckDeformation.at_dualNumber
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:06.73501+00:00
-- url     : https://prove2.me/theorems/f77349ee-ec32-569d-9a5f-d9297ae675d2
-- title:
--   Grothendieck Deformation: at dual Number
-- statement:
--   The Grothendieck Deformation construction uses the at dual Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrothendieckDeformation.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrothendieckDeformation.lean#L31-L38

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Theorems.hex_03.hex_19.Thm_GlobalTheory_Published_GrothendieckMessing_at_dualNumber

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
open DividedPowers GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckDeformation
set_option autoImplicit false
open DividedPowers

theorem GlobalTheory.Published.GrothendieckDeformation.at_dualNumber (H : _root_.GlobalTheory.Published.GrothendieckDeformation) (R : Type)
    [CommRing R] :
    _root_.GlobalTheory.Published.GrothendieckMessing.At
      (_root_.GlobalTheory.DeRham.epsDP R) (TrivSqZeroExt.fstHom R R R).toRingHom := by sorry
