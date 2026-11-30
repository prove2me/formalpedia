-- Prove2me | Theorems.hex_fb.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_th_clauses
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.th_clauses
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:19:56.767054+00:00
-- url     : https://prove2.me/theorems/fbb40e9a-77f0-554b-8b1c-d87912534e6b
-- title:
--   Fun Alg: th clauses
-- statement:
--   The Fun Alg construction uses the th clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L262-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L262-L368

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
  [AddCommGroup W] {A : Subalgebra R (T → R)} {L : Type} [AddCommGroup L] [Module R L] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.th_clauses {C : Type} [AddCommGroup C] [Module R C] (toN : W → T) (fromN : T → W) (h1 : fromN 1 = 0) (h0 : toN 0 = 1)
    (hft : ∀ a, fromN (toN a) = a) (hst : ∀ f ∈ A, (fun t => f (toN (fromN t))) ∈ A)
    (M : AddSubgroup (W → Ω)) (hM : ∀ g, g ∈ M ↔ ∃ f ∈ A, ∀ a, ((f (toN a) : R) : Ω) = g a)
    (hMR : ∀ a ∈ R, ∀ g ∈ M, a • g ∈ M)
    (I : Submodule R (T → R)) (hI : ∀ f, f ∈ I ↔ f ∈ A ∧ f 1 = 0) (cl : I →ₗ[R] C)
    (θ : Module.Dual R L →ₗ[R] C) (hsurj : Function.Surjective θ)
    (Der : (T → R) → Module.Dual R L → Prop)
    (hDer : ∀ (f : I) (w : Module.Dual R L), θ w = cl f ↔ Der f.1 w)
    (N : ℕ) (hker : ∀ w, θ w = 0 ↔ ∃ u, w = N • u)
    (ev : Module.Dual R L →ₗ[R] (Fin r → Ω)) (Λ : AddSubgroup (Fin r → Ω))
    (H1 : ∀ u, ev u ∈ dotDual R Λ)
    (H2 : ∀ m ∈ dotDual R Λ, ∃ u, ev u = m ∧ ∃ f : I,
      (∀ t, f.1 (toN (fromN t)) = f.1 t) ∧ θ u = cl f)
    (Th : AddSubgroup ((W → Ω) × (Fin r → Ω)))
    (hTh : Th = AddSubgroup.closure {z | z.1 ∈ M ∧ z.1 0 = 0 ∧ ∃ (f : T → R) (u : Module.Dual R L),
      (∀ t, ((f t : R) : Ω) = z.1 (fromN t)) ∧ Der f u ∧ ∀ k, z.2 k = ev u k}) :
    (∀ a ∈ R, ∀ v ∈ Th, a • v ∈ Th) ∧ (∀ g, (∃ m, (g, m) ∈ Th) ↔ g ∈ M ∧ g 0 = 0) ∧
      (∀ m, (∃ g, (g, m) ∈ Th) ↔ m ∈ dotDual R Λ) ∧
      ∀ m, (0, m) ∈ Th ↔ m ∈ mulLat (N : Ω) (dotDual R Λ) := by sorry
