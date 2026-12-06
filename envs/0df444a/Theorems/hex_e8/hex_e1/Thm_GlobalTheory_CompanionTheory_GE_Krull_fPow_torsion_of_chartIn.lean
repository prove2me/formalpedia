-- Prove2me | Theorems.hex_e8.hex_e1.Thm_GlobalTheory_CompanionTheory_GE_Krull_fPow_torsion_of_chartIn
-- name    : GlobalTheory.CompanionTheory.GE.Krull.fPow_torsion_of_chartIn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:22:25.373517+00:00
-- url     : https://prove2.me/theorems/e8e17863-7e78-5ae0-a2db-fee0292b4dd1
-- title:
--   Krull: f Pow torsion of chart In
-- statement:
--   The Krull construction uses the f Pow torsion of chart In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacobsonIdealFaithfulModule.lean#L15-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacobsonIdealFaithfulModule.lean#L15-L57

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_2b.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorPrimeOverIdealCompletionStatement
import Definitions.hex_74.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorPrimeLocalizationCriterionStatement
import Definitions.hex_d8.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalPrimeCriterionStatement
import Definitions.hex_fd.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalPrimeExistsStatement
import Definitions.hex_76.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorNoetherianAffineOpenStatement
import Definitions.hex_f1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobsonIdealFaithfulModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Krull

theorem GlobalTheory.CompanionTheory.GE.Krull.fPow_torsion_of_chartIn : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) {Z : Scheme.{0}} (ψ : Z ⟶ J.subscheme), IsProper ψ → ∀ (V : X.Opens) (hV : IsAffineOpen V) [IsNoetherianRing Γ(X, V)] (I : Ideal Γ(X, V)) {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra Γ(X, V) R] {M : Type} [AddCommGroup M] [Module R M] [Module Γ(X, V) M] [IsScalarTower Γ(X, V) R M] [Module.Finite R M], I.map (algebraMap Γ(X, V) R) ≤ Ideal.jacobson ⊥ → (∀ a ∈ J.ideal ⟨V, hV⟩, ∀ m : M, a • m = 0) → ∀ f : Γ(X, V), IsIso (ψ ∣_ (J.subschemeι ⁻¹ᵁ X.basicOpen f)) → ∀ y : M, (∀ n, ChartIn (ψ ≫ J.subschemeι) V (I ^ (n + 1) • ⊤ : Submodule Γ(X, V) M) y) → ∃ k : ℕ, f ^ k • y = 0 := by sorry
