-- Prove2me | Theorems.hex_f2.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_genMap_specializes
-- name    : GlobalTheory.CompanionTheory.Ar.LieTangent.genMap_specializes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:55.045856+00:00
-- url     : https://prove2.me/theorems/f2f22a9b-2daa-4098-a631-857dd67d4fdc
-- title:
--   Lie Tangent: gen Map specializes
-- statement:
--   The Lie Tangent construction uses the gen Map specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L322-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L322-L327

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.LieTangent
open LieInh
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.Ar.LieTangent.genMap_specializes (p : Cpt ξ) {y : X} (hy : genPt ξ ⤳ y) (c : y ⤳ p.1) (s : X.presheaf.stalk p.1) :
    genMap ξ ⟨y, hy⟩ (X.presheaf.stalkSpecializes c s) = genMap ξ p s := by sorry
