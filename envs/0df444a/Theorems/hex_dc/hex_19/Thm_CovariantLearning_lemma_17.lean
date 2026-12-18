-- Prove2me | Theorems.hex_dc.hex_19.Thm_CovariantLearning_lemma_17
-- name    : CovariantLearning.lemma_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:19.882919+00:00
-- url     : https://prove2.me/theorems/dc190fdb-92d6-5724-8b38-b42819087f6d
-- title:
--   Lemma 17 — heterodyne amplitude K_{x,p} = π^{−1/2}⟨α|, hence the coherent-state POVM π^{−1}|α⟩⟨α|d²α
-- statement:
--   **Lemma 17** (heterodyne measurement amplitude [LR09]), arXiv:2609.39280v1, p. 43. For `α = x + ip` and every (finite-particle) input `|χ⟩`, `K_{x,p}|χ⟩ = (⟨x|_A ⟨p|_B) U_BS(|χ⟩|0⟩)` equals `π^{-1/2}⟨α|χ⟩`. Hence the single-mode heterodyne POVM is `π^{-1}|α⟩⟨α| d²α`: the outcome density of `(x, p)` is `π^{-1}|⟨α|χ⟩|²`, and it integrates to `‖χ‖²`.
--
--   Differences from the source:
--   - encoding: input state |χ⟩ (any state of the mode) and the pointwise functional K_{x,p} → finite-particle states χ = Σ_{n≤N} χ_n|n⟩ (every N), wave functions through Hermite functions; U_BS acting on two-mode wave functions as the coordinate rotation (x_A, x_B) ↦ ((x_A+x_B)/√2, (x_A−x_B)/√2), ⟨p|ψ⟩ = (2π)^{-1/2}∫e^{-ipy}ψ(y)dy; reason: pointwise evaluation is defined on finite-particle states, a dense subspace; the POVM statement is the density identity plus its normalization
-- source:
--   arXiv:2609.39280v1, Lemma 17, p. 43

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 17** (heterodyne measurement amplitude [LR09]), arXiv:2609.39280v1, p. 43. For
`α = x + ip` and every (finite-particle) input `|χ⟩`, `K_{x,p}|χ⟩ = (⟨x|_A ⟨p|_B) U_BS(|χ⟩|0⟩)`
equals `π^{-1/2}⟨α|χ⟩`. Hence the single-mode heterodyne POVM is `π^{-1}|α⟩⟨α| d²α`: the outcome
density of `(x, p)` is `π^{-1}|⟨α|χ⟩|²`, and it integrates to `‖χ‖²`. -/
theorem lemma_17 :
    (∀ (N : ℕ) (χ : Fin (N + 1) → ℂ) (x p : ℝ),
      hetK χ x p = ((Real.sqrt Real.pi : ℂ)⁻¹) * cohBraket ((x : ℂ) + p * Complex.I) χ) ∧
    (∀ (N : ℕ) (χ : Fin (N + 1) → ℂ) (A : Set ℂ), MeasurableSet A →
      ∫⁻ z : ℝ × ℝ in {z | (z.1 : ℂ) + z.2 * Complex.I ∈ A},
          ENNReal.ofReal (Complex.normSq (hetK χ z.1 z.2)) =
        ∫⁻ α : ℂ in A, ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi)) ∧
    (∀ (N : ℕ) (χ : Fin (N + 1) → ℂ),
      ∫⁻ α : ℂ, ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi) =
        ENNReal.ofReal (∑ n, Complex.normSq (χ n))) := by sorry

end CovariantLearning
