-- Prove2me | Theorems.hex_fb.hex_7e.Thm_GlobalTheory_MuLift_exists_root
-- name    : GlobalTheory.MuLift.exists_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:53:15.621305+00:00
-- url     : https://prove2.me/theorems/fb7e19ae-403a-5d50-8f02-a8f77e2b2e9a
-- title:
--   Mu Lift: exists root
-- statement:
--   The Mu Lift construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameOnBaseCharacter.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameOnBaseCharacter.lean#L28-L59

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameOnBaseCharacter
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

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
open GlobalTheory GlobalTheory.MuLift

theorem GlobalTheory.MuLift.exists_root {R A : Type} [CommRing R] [CommRing A] (c : R →+* R) (hc : ∀ z, c (c z) = z) (S : Subring R)
    (hS : ∀ z ∈ S, c z ∈ S) (p : R →+* A) {e d : R} (he : e * e = e) (hef : e * c e = 0) (heS : e ∈ S)
    (hpe : p e = 0) (hpf : p (c e) = 0) (x : Rˣ) (hx : (x : R) = d * c x) (h1 : p x = 1) (h2 : (x : R) ∈ S)
    (h3 : ((x⁻¹ : Rˣ) : R) ∈ S) :
    ∃ y : Rˣ, (y : R) = d * c y ∧ p y = 1 ∧ (y : R) ∈ S ∧ ((y⁻¹ : Rˣ) : R) ∈ S ∧ c e * y = c e ∧ e * y = e * d := by sorry
