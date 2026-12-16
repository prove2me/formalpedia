-- Prove2me | Theorems.hex_eb.hex_81.Thm_GlobalTheory_LocAcycDegOne_unitsL
-- name    : GlobalTheory.LocAcycDegOne.unitsL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:20:29.053025+00:00
-- url     : https://prove2.me/theorems/eb81e88e-d68d-563c-9269-aaf406557381
-- title:
--   Loc Acyc Deg One: units L
-- statement:
--   The Loc Acyc Deg One construction uses the units L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyGenericFibreHenselLineSubsing.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyGenericFibreHenselLineSubsing.lean#L14-L17

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerVanishingStatement
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologySpecTwistIndependentStatement
import Definitions.hex_4e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjOfStrictHenselisationPolynomialStatement
import Definitions.hex_d8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianDirectedUnionSubalgebrasStatement
import Definitions.hex_d6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicGenericFibreQuotientStrictHenselisationNoTorsStatement
import Definitions.hex_ab.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyGenericFibreHenselLineSubsing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocAcycDegOne
open scoped TensorProduct

theorem GlobalTheory.LocAcycDegOne.unitsL : ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) → ∀ (A : Type) [CommRing A] [Algebra (Polynomial T) A] [Algebra T A] [IsScalarTower T (Polynomial T) A], SH A → (∀ a : A, ∃ (E : Type) (_ : CommRing E) (_ : Algebra (Polynomial T) E) (_ : Algebra.Etale (Polynomial T) E) (φ : E →ₐ[Polynomial T] A), a ∈ φ.range) → ∀ u : (TensorProduct T (FractionRing T) A)ˣ, ∃ v : (TensorProduct T (FractionRing T) A)ˣ, v ^ q = u := by sorry
