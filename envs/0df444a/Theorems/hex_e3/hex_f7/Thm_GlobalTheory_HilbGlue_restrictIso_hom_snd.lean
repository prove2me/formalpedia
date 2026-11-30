-- Prove2me | Theorems.hex_e3.hex_f7.Thm_GlobalTheory_HilbGlue_restrictIso_hom_snd
-- name    : GlobalTheory.HilbGlue.restrictIso_hom_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:10:07.372936+00:00
-- url     : https://prove2.me/theorems/e3f7235c-9180-5d31-b8dc-bd11b2a9bfa0
-- title:
--   Hilb Glue: restrict Iso hom snd
-- statement:
--   The Hilb Glue construction uses the restrict Iso hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertFunctorLocalRepresentingDataOfRestrict.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertFunctorLocalRepresentingDataOfRestrict.lean#L50-L52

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
variable {S Z : Scheme.{0}} (z : Z ⟶ S) (W : S.Opens)

theorem GlobalTheory.HilbGlue.restrictIso_hom_snd {Y : Scheme.{0}} (b : Y ⟶ W.toScheme) :
    (restrictIso z W b).hom ≫ pullback.snd z (b ≫ W.ι) = pullback.snd (z ∣_ W) b := by sorry
