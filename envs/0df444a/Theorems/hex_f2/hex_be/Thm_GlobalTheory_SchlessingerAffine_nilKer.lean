-- Prove2me | Theorems.hex_f2.hex_be.Thm_GlobalTheory_SchlessingerAffine_nilKer
-- name    : GlobalTheory.SchlessingerAffine.nilKer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:47:39.717134+00:00
-- url     : https://prove2.me/theorems/f2be8065-ccac-573d-818a-60a22a0fb8f9
-- title:
--   Schlessinger Affine: nil Ker
-- statement:
--   The Schlessinger Affine construction uses the nil Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutAffineFlatAndPushouts.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutAffineFlatAndPushouts.lean#L8-L31

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProductStatement
import Definitions.hex_d9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutAffineFlatAndPushouts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.SchlessingerAffine

theorem GlobalTheory.SchlessingerAffine.nilKer {A B C D : CommRingCat.{0}} (e : A ≅ B) (g : B ⟶ C) (e' : C ≅ D)
    (h : IsNilpotent (RingHom.ker g.hom)) : IsNilpotent (RingHom.ker (e.hom ≫ g ≫ e'.hom).hom) := by sorry
