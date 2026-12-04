-- Prove2me | Theorems.hex_e2.hex_52.Thm_GlobalTheory_CompanionTheory_GE_SerreVan_serre_vanishing
-- name    : GlobalTheory.CompanionTheory.GE.SerreVan.serre_vanishing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:59:50.644605+00:00
-- url     : https://prove2.me/theorems/e2523b17-e894-5b5d-ae32-d3e574d0bba9
-- title:
--   Serre Van: serre vanishing
-- statement:
--   The Serre Van construction uses the serre vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L73-L86

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
import Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.SerreVan
variable {B : Type} [CommRing B] {M : ℕ}
variable {P Q : Ideal (MvPolynomial (Fin M) B)}

theorem GlobalTheory.CompanionTheory.GE.SerreVan.serre_vanishing : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (N : ℕ)
    (P : Ideal (MvPolynomial (Fin (N + 1)) B)), HomogIdeal P →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (k : ℕ) (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) B),
      (∀ i, (f i).IsHomogeneous (n + k)) →
      (∀ i j, ∃ m : ℕ, (X i * X j) ^ m * (X j ^ k * f i - X i ^ k * f j) ∈ P) →
      ∃ g : MvPolynomial (Fin (N + 1)) B, g.IsHomogeneous n ∧
        ∀ i, ∃ m : ℕ, X i ^ m * (X i ^ k * g - f i) ∈ P := by sorry
