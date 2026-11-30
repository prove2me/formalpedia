-- Prove2me | Theorems.hex_f2.hex_da.Thm_GlobalTheory_PolynomialPushoutEquivalence_isPushout_poly
-- name    : GlobalTheory.PolynomialPushoutEquivalence.isPushout_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:16:52.226299+00:00
-- url     : https://prove2.me/theorems/f2dac481-8adb-5b0c-991c-69bd6e976ad9
-- title:
--   Polynomial Pushout Equivalence: is Pushout poly
-- statement:
--   The Polynomial Pushout Equivalence construction uses the is Pushout poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutPoly.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutPoly.lean#L24-L30

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open GlobalTheory GlobalTheory.PolynomialPushoutEquivalence

theorem GlobalTheory.PolynomialPushoutEquivalence.isPushout_poly {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPushout (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (Polynomial.mapRingHom φ)) (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) := by sorry
