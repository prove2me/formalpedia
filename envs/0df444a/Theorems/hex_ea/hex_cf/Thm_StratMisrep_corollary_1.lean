-- Prove2me | Theorems.hex_ea.hex_cf.Thm_StratMisrep_corollary_1
-- name    : StratMisrep.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:10.250668+00:00
-- url     : https://prove2.me/theorems/eacf92b5-f8f1-5ae0-801f-448c138eef66
-- title:
--   Corollary 1 — effort ($Q>U$) forces (ĉIF) to bind and $Q=Q_E$ a.e. there
-- statement:
--   Let $\alpha \in (0,1)$ and let $(Q, U)$ be optimal for $(\hat P_\alpha)$. Then $Q(\theta) > U(\theta)$ implies $\mathcal Q(\theta) - \int_\theta^{\bar\theta} Q_E(t)\, dF(t) = 0$, and $Q(\theta) = Q_E(\theta)$ for almost every type $\theta$ with $Q(\theta) > U(\theta)$.
--
--   Differences from the source:
--   - reading: Q(θ) = Q_E(θ) almost everywhere → for Lebesgue-almost every θ ∈ Θ with Q(θ) > U(θ), Q(θ) = Q_E(θ); reason: the proof differentiates the binding constraint on the set where Q > U; a global a.e. claim is false (no-effort intervals have Q ≠ Q_E)
--   - reading: the optimal contest / (Q, U) is optimal → every optimal solution (Q, U) of (P̂_α) for the stated (n, k) (IsOptimal: admissible and objective ≥ that of every admissible pair); reason: Lemma 3 reduces the design problem to (P̂_α) (p. 10); the proofs treat an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Corollary 1, p. 28

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep

open MeasureTheory

/-- **Corollary 1** (arXiv:2603.04173v1, Corollary 1, p. 28). If `(Q, U)` is optimal for
`(P̂_α)`, `α ∈ (0, 1)`, then `Q(θ) > U(θ)` implies `𝒬(θ) − ∫_θ^θ̄ Q_E(t) dF(t) = 0`, and
`Q(θ) = Q_E(θ)` for almost every such `θ`.

**Formalization Note** "Almost everywhere" is read on the set `{θ ∈ Θ : Q(θ) > U(θ)}` (Lebesgue
measure), the set on which the proof differentiates the binding constraint. -/
theorem corollary_1 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    (∀ θ ∈ Set.Icc D.lo D.hi, U θ < Q θ → cumAlloc D Q θ - cumAlloc D (QE D n k) θ = 0) ∧
      ∀ᵐ θ ∂volume, θ ∈ Set.Icc D.lo D.hi → U θ < Q θ → Q θ = QE D n k θ := by sorry

end StratMisrep
