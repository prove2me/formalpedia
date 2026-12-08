-- Prove2me | Theorems.hex_ea.hex_88.Thm_QCTradeoff_lemma_10_2
-- name    : QCTradeoff.lemma_10_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:02.483209+00:00
-- url     : https://prove2.me/theorems/ea886667-1317-55ec-8560-462ffd14c08c
-- title:
--   Lemma 10.2 — an $\epsilon$-fine Borel partition of the state space into $\max(1,C(d)\epsilon^{-d^2})$ cells (corrected)
-- statement:
--   For every dimension $d$ there is a constant $C(d)$, depending only on $d$, such that for every $\epsilon>0$ there exists a partition of the state space $S(\mathbb C^d)$ into $m\le\max(1,C(d)\epsilon^{-d^2})$ Borel sets, each of radius at most $\epsilon$: in each part $S_i$ there exists a state $\sigma_i$ such that $\|\rho-\sigma_i\|_1\le\epsilon$ for all $\rho\in S_i$.
--
--   Differences from the source:
--   - correction: m ≤ C(d) ε^{-d²} → m ≤ max(1, C(d) ε^{-d²}); reason: a partition of the nonempty state space has m ≥ 1 cells, while C(d) ε^{-d²} < 1 for ε large (d ≥ 1); for ε ≥ 2 one cell works since ‖ρ − σ‖₁ ≤ 2. For 0 < ε ≤ 2 the printed bound holds with C(d) ≥ 2^{d²} (the proof gives (2√2 d³)^{d²}), so only the large-ε case changes
--   - reading: "in each part S_i there exists a state σ_i" → σ_i ∈ S_i; reason: "in each part … there exists" places σ_i in the part
--   - encoding: Borel sets of S(H), trace norm → measurable sets of matrices viewed as functions Fin d → Fin d → ℂ (Borel σ-algebra), partition of the density matrices, the published trace norm; reason: same objects
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Lemma 10.2, p. 39

import Mathlib
import Definitions.hex_2d.hex_6c.Def_QCTradeoff_InfiniteSource

set_option autoImplicit false

open Matrix
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QCTradeoff

/-- **Lemma 10.2** (arXiv:quant-ph/0204038v1, p. 39; corrected: `m ≤ max(1, C(d) ε^{-d²})`). For every
dimension `d` there is a constant `C(d)` such that for every `ε > 0` the state space `S(ℂ^d)` has a
partition into `m ≤ max(1, C(d) ε^{-d²})` Borel sets, each of radius at most `ε`: every part `S_i`
contains a state `σ_i` with `‖ρ − σ_i‖₁ ≤ ε` for all `ρ ∈ S_i`. -/
theorem lemma_10_2 (d : ℕ) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (S : Fin m → Set (Fin d → Fin d → ℂ)),
      (m : ℝ) ≤ max 1 (C * ε ^ (-((d : ℝ) ^ 2))) ∧
      (∀ i, MeasurableSet (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, ∀ ρ ∈ S i, IsDensity (Matrix.of ρ)) ∧
      (∀ ρ : Fin d → Fin d → ℂ, IsDensity (Matrix.of ρ) → ∃ i, ρ ∈ S i) ∧
      ∀ i, ∃ σ ∈ S i, ∀ ρ ∈ S i, WildeQIT.traceNorm (Matrix.of ρ - Matrix.of σ) ≤ ε := by sorry

end QCTradeoff
