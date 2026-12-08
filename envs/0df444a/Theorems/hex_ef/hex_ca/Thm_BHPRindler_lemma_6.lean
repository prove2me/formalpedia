-- Prove2me | Theorems.hex_ef.hex_ca.Thm_BHPRindler_lemma_6
-- name    : BHPRindler.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:29.249423+00:00
-- url     : https://prove2.me/theorems/efca9a9f-3779-5292-9ab2-04cc9827465d
-- title:
--   Lemma 6 — a pure state whose marginal is close to a pure state is close to a product
-- statement:
--   Let $|\rho\rangle_{AB}$ be a bipartite pure state and $|\psi\rangle_A$ a pure state of $A$ (finite dimensions), and $\kappa\ge0$. If $\|\rho_A-\psi_A\|_1\le\kappa$, then there is a pure state $|\omega\rangle_B$ with $\|\rho_{AB}-\psi_A\otimes\omega_B\|_1\le2\sqrt\kappa$ (trace norms unhalved).
--
--   Differences from the source:
--   - reading: Hilbert spaces of Section 2 (dimension unstated) → finite index types (finite-dimensional systems); reason: Section 2 is read for finite dimensions: the converse uses Lemma 9 (Alicki–Fannes), stated for finite-dimensional systems, and the max of Theorem 5 is attained; declared in the plan
--   - encoding: κ an arbitrary bound in ‖ρ_A − ψ_A‖₁ ≤ κ → the binder 0 ≤ κ (trace norm in [0, ∞] compared with ENNReal.ofReal κ); reason: a trace norm is ≥ 0, so the source hypothesis cannot hold for κ < 0; the binder excludes only cases where the source statement is vacuous
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Lemma 6, p. 8

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Lemma 6** (arXiv:1007.0997v3, p. 8). Let `|ρ⟩_{AB}` be a bipartite pure state and `|ψ⟩_A` a
pure state of `A` (finite-dimensional). If `‖ρ_A − ψ_A‖₁ ≤ κ` then there is a pure state `|ω⟩_B`
with `‖ρ_{AB} − ψ_A ⊗ ω_B‖₁ ≤ 2√κ`. Trace norms unhalved. -/
theorem lemma_6 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : a × b → ℂ) (hρ : DepolGaussian.IsUnitVec ρ) (ψ : a → ℂ) (hψ : DepolGaussian.IsUnitVec ψ)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (h : DepolGaussian.traceNorm
        (ZeroCapacityChannels.ptraceRight (DepolGaussian.pureState ρ) - DepolGaussian.pureState ψ)
        ≤ ENNReal.ofReal κ) :
    ∃ ω : b → ℂ, DepolGaussian.IsUnitVec ω ∧
      DepolGaussian.traceNorm
          (DepolGaussian.pureState ρ - DepolGaussian.pureState ψ ⊗ₖ DepolGaussian.pureState ω)
        ≤ ENNReal.ofReal (2 * Real.sqrt κ) := by sorry

end BHPRindler
