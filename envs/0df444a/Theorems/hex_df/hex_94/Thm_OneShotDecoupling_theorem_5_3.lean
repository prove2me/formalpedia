-- Prove2me | Theorems.hex_df.hex_94.Thm_OneShotDecoupling_theorem_5_3
-- name    : OneShotDecoupling.theorem_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:03.495551+00:00
-- url     : https://prove2.me/theorems/df94c9ba-831a-5ed5-ab12-45c3fb3b2a3a
-- title:
--   Theorem 5.3 (Converse for Quantum State Merging) — $l^\varepsilon\ge H^{4\sqrt{2\varepsilon}+3\varepsilon}_{\max}(A|B)_\rho-2\log\frac1\varepsilon$
-- statement:
--   The minimal entanglement cost for quantum state merging of $\rho_{AB}\in\mathcal S_=(\mathcal H_{AB})$ with error $\varepsilon>0$ is lower bounded by $l^\varepsilon\ge H^{4\sqrt{2\varepsilon}+3\varepsilon}_{\max}(A|B)_\rho-2\log(1/\varepsilon)$ (103). This holds for every purification $\rho_{ABE}$ of $\rho_{AB}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - reading: "the minimal entanglement cost for quantum state merging of ρ_AB with error ε" (Definition 5.1, footnote 6) → minMergingCost ψ ε: the infimum in EReal of log K − log L over K, L ≥ 1 and all merging protocols; reason: footnote 6: K, L ∈ N, so the minimum need not be attained; the infimum is the quantity bounded, and it is −∞ when costs are unbounded below (ε ≥ 1)
--   - reading: "a purification ρ_ABE of ρ_AB" → stated for every purification |ψ⟩ of ρ_AB on every finite reference system E; reason: Definition 5.1 says a purification; purifications differ by an isometry on E, which commutes with E ⊗ id_E and preserves the purified distance, so the cost does not depend on the choice
--   - encoding: systems A_0, B_0, A_1, B_1 with maximally entangled Φ^K, Φ^L of Schmidt rank K, L; B' a copy of A → A_0 = B_0 = C^K, A_1 = B_1 = C^L with the standard maximally entangled states, B' = C^A; reason: local isometric embeddings and compressions to the Schmidt supports are one-way LOCC and preserve the purified distance, so the set of achievable costs is unchanged
--   - encoding: local operation and classical forward communication process → E = Σ_x 𝒜_x ⊗ ℬ_x over finitely many outcomes x, {𝒜_x} CP maps whose sum is a TPCPM and every ℬ_x a TPCPM; reason: this is the definition of a one-way LOCC map in finite dimensions
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Theorem 5.3, p. 23

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
import Definitions.hex_c6.hex_f9.Def_OneShotDecoupling_Merging

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Theorem 5.3** (Converse for Quantum State Merging), p. 23, (103). The minimal entanglement
cost for quantum state merging of `ρ_AB ∈ S_=(H_AB)` with error `ε > 0` satisfies
`l^ε ≥ H^{4√(2ε)+3ε}_max(A|B)_ρ − 2 log(1/ε)` (for any purification `ρ_ABE = |ψ⟩⟨ψ|`). -/
theorem theorem_5_3 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (ψ : (A × B) × E → ℂ) (hψ : IsPurification ψ ρ) (ε : ℝ) (hε : 0 < ε) :
    smoothHmax (4 * Real.sqrt (2 * ε) + 3 * ε) ρ - ((2 * Real.logb 2 (1 / ε) : ℝ) : EReal)
      ≤ minMergingCost ψ ε := by sorry

end OneShotDecoupling
