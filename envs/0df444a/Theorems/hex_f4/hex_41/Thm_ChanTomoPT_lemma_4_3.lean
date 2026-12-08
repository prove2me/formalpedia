-- Prove2me | Theorems.hex_f4.hex_41.Thm_ChanTomoPT_lemma_4_3
-- name    : ChanTomoPT.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:17.227756+00:00
-- url     : https://prove2.me/theorems/f441f858-f37a-5dfe-b014-04fa0783ef6e
-- title:
--   Lemma 4.3 — |V⟩⟩⟨⟨V|^{⊗n} ≤ Σ_S λ_S Γ_S with Σ λ_S ≤ 3d⁴ exp(∛(54n²ε²d²))
-- statement:
--   Suppose $d\ge2$ and $n\le\frac1{\sqrt2e^5}d^2/\varepsilon$. There are positive numbers $\{\lambda_S\}_{S\subseteq[n]}$ such that for any $V\in N$: $\sum_S\lambda_S\le3d^4\exp(\sqrt[3]{54n^2\varepsilon^2d^2})$ and $|V\rangle\!\rangle\langle\!\langle V|^{\otimes n}\le\sum_S\lambda_S\Gamma_S$.
--
--   Differences from the source:
--   - reading: Section 4.1.1 standing assumptions → D ≥ d ≥ 2, ε ∈ (0, 1/2) as hypotheses; reason: trap 19: section assumptions are binders
--   - generalization: for any V ∈ N (N ⊆ {V_{ε,U}} of Theorem 4.1) → for every V_{ε,U}, U ∈ U_{d′}; reason: every N of Theorem 4.1 is a subset; the λ_S are still chosen before V
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 4.3, p. 30

import Mathlib
import Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 4.3** (arXiv:2604.17369v2, Lemma 4.3, p. 30). In the Type I construction (§4.1.1:
`D ≥ d`, `ε ∈ (0, 1/2)`), suppose `d ≥ 2` and `n ≤ d² / (√2 e⁵ ε)`. There are positive numbers
`{λ_S | S ⊆ [n]}` such that for every `V ∈ N`
`∑_S λ_S ≤ 3 d⁴ exp(∛(54 n² ε² d²))` and `|V⟩⟩⟨⟨V|^{⊗n} ≤ ∑_S λ_S Γ_S` (33).

`N` is any subset of `{V_{ε,U} | U ∈ U_{d′}}` in Theorem 4.1; the `λ_S` are chosen first and the
operator inequality is stated for every `V_{ε,U}`, `U ∈ U_{d′}`, which covers every such `N`.
`≤` is the Löwner order. -/
theorem lemma_4_3 (d D n : ℕ) (hd : 2 ≤ d) (hdD : d ≤ D) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : (n : ℝ) ≤ 1 / (Real.sqrt 2 * Real.exp 5) * d ^ 2 / ε) :
    ∃ lam : Finset (Fin n) → ℝ, (∀ S, 0 < lam S) ∧
      ∑ S, lam S ≤ 3 * (d : ℝ) ^ 4 * Real.exp ((54 * (n : ℝ) ^ 2 * ε ^ 2 * d ^ 2) ^ (1 / 3 : ℝ)) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin (dPrime d)) ℂ,
        (∑ S, ((lam S : ℝ) : ℂ) • GammaS d D n ε S - outerVec (vecPow (VI d D ε U) n)).PosSemidef := by sorry

end ChanTomoPT
