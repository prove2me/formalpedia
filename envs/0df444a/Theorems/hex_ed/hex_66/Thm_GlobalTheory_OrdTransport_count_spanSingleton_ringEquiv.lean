-- Prove2me | Theorems.hex_ed.hex_66.Thm_GlobalTheory_OrdTransport_count_spanSingleton_ringEquiv
-- name    : GlobalTheory.OrdTransport.count_spanSingleton_ringEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:00:40.579638+00:00
-- url     : https://prove2.me/theorems/ed66b28b-9a2e-4c12-a865-4cac8df917e2
-- title:
--   Ord Transport: count span Singleton ring Equiv
-- statement:
--   The Ord Transport construction uses the count span Singleton ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CountSpanSingletonRingEquiv.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CountSpanSingletonRingEquiv.lean#L9-L26

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CountSpanSingletonRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain Polynomial
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.OrdTransport

theorem GlobalTheory.OrdTransport.count_spanSingleton_ringEquiv : ∀ (A F : Type) [CommRing A] [IsDedekindDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] (τ : A ≃+* A) (σ : F ≃+* F),
    (∀ a : A, σ (algebraMap A F a) = algebraMap A F (τ a)) → ∀ v w : HeightOneSpectrum A,
    (∀ a : A, a ∈ v.asIdeal ↔ τ a ∈ w.asIdeal) → ∀ x : F, x ≠ 0 →
    FractionalIdeal.count F w (FractionalIdeal.spanSingleton A⁰ (σ x)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton A⁰ x) := by sorry
