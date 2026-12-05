-- Prove2me | Theorems.hex_e9.hex_25.Thm_WeilConjectures_TraceFormula_Proj_five_bijective
-- name    : WeilConjectures.TraceFormula.Proj.five_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:41.891286+00:00
-- url     : https://prove2.me/theorems/e925c3bd-2ad7-5561-9232-09a43e55c24b
-- title:
--   The five lemma for abelian groups
-- statement:
--   Given a commutative ladder of two exact sequences of five abelian groups, if the two outer maps on each side are bijective (surjective at the first, injective at the fifth position suffices), then the middle map is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem WeilConjectures.TraceFormula.Proj.five_bijective {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (u₁ : A₁ →+ A₂) (u₂ : A₂ →+ A₃) (u₃ : A₃ →+ A₄) (u₄ : A₄ →+ A₅)
    (v₁ : B₁ →+ B₂) (v₂ : B₂ →+ B₃) (v₃ : B₃ →+ B₄) (v₄ : B₄ →+ B₅)
    (φ₁ : A₁ →+ B₁) (φ₂ : A₂ →+ B₂) (φ₃ : A₃ →+ B₃) (φ₄ : A₄ →+ B₄) (φ₅ : A₅ →+ B₅)
    (h₁ : ∀ a, φ₂ (u₁ a) = v₁ (φ₁ a)) (h₂ : ∀ a, φ₃ (u₂ a) = v₂ (φ₂ a))
    (h₃ : ∀ a, φ₄ (u₃ a) = v₃ (φ₃ a)) (h₄ : ∀ a, φ₅ (u₄ a) = v₄ (φ₄ a))
    (eA₂ : ∀ a, u₂ a = 0 → ∃ b, u₁ b = a) (eA₃ : ∀ a, u₃ a = 0 → ∃ b, u₂ b = a)
    (eA₄ : ∀ a, u₄ a = 0 → ∃ b, u₃ b = a) (cA₂ : ∀ a, u₂ (u₁ a) = 0) (cA₃ : ∀ a, u₃ (u₂ a) = 0)
    (eB₂ : ∀ b, v₂ b = 0 → ∃ c, v₁ c = b) (eB₃ : ∀ b, v₃ b = 0 → ∃ c, v₂ c = b)
    (eB₄ : ∀ b, v₄ b = 0 → ∃ c, v₃ c = b) (cB₃ : ∀ b, v₃ (v₂ b) = 0) (cB₄ : ∀ b, v₄ (v₃ b) = 0)
    (s₁ : Function.Surjective φ₁) (b₂ : Function.Bijective φ₂) (b₄ : Function.Bijective φ₄)
    (i₅ : Function.Injective φ₅) : Function.Bijective φ₃ := by sorry
