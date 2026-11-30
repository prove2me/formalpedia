-- Prove2me | Theorems.hex_e6.hex_43.Thm_GlobalTheory_CompanionTheory_Different_padicValInt_discr_mul_count_eq
-- name    : GlobalTheory.CompanionTheory.Different.padicValInt_discr_mul_count_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:39.329184+00:00
-- url     : https://prove2.me/theorems/e643a97e-597d-473c-8c76-a14b27d7a1cb
-- title:
--   Different: padic Val Int discr mul count eq
-- statement:
--   The Different construction uses the padic Val Int discr mul count eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DiscriminantValuationDifferent.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DiscriminantValuationDifferent.lean#L8-L23

import Mathlib
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantValuationDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Different

theorem GlobalTheory.CompanionTheory.Different.padicValInt_discr_mul_count_eq :
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)),
      P.IsPrime → (p : 𝓞 E) ∈ P →
      ((padicValInt p (discr E) : ℕ)) * (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count P =
        (normalizedFactors (differentIdeal ℤ (𝓞 E))).count P * Module.finrank ℚ E := by sorry
