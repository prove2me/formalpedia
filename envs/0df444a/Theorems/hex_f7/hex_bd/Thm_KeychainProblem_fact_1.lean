-- Prove2me | Theorems.hex_f7.hex_bd.Thm_KeychainProblem_fact_1
-- name    : KeychainProblem.fact_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:31.167493+00:00
-- url     : https://prove2.me/theorems/f7bda288-7b1f-5e5c-949d-6251c82687df
-- title:
--   Fact 1 — antichain functions are XOS, monotone and normalized
-- statement:
--   If $f:2^{[m]}\to\mathbb R_{\ge0}$ is an antichain function, $f(S)=\max_{A\in\mathrm{AC}(S)}w(A)$ for weights $w\ge0$ and laminar type sets, then $f$ is XOS, monotone and normalized.
--
--   Differences from the source:
--   - encoding: type sets T_i ⊆ a ground set T = {t_1, …, t_k} → type sets are subsets of Fin c; reason: a finite ground set, as in footnote 4
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Fact 1, p. 13

import Mathlib
import Definitions.hex_3b.hex_d0.Def_KeychainProblem_Auctions

namespace KeychainProblem

/-- **Fact 1** (XOS, Monotonicity, and Normalized) (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and
Xu, The Keychain Problem, arXiv:2509.06187v2, Fact 1, p. 13). If `f` is an antichain function
(Definition 5: `f(S) = max_{A ∈ AC(S)} w(A)` for weights `w ≥ 0` and laminar type sets), then
`f` is XOS, monotone, and normalized.

**Formalization Note.** Items `Fin m`; the type sets live in a finite ground set `Fin c`; XOS
is Definition 8's first form (maximum of finitely many additive clauses with real
coefficients), the published `CompDesignBFM.IsXOS`. -/
theorem fact_1 (m : ℕ) (f : Finset (Fin m) → ℝ) (hf : IsAntichainFn f) :
    CompDesignBFM.IsXOS f ∧ IsMonotoneSF f ∧ IsNormalized f := by sorry

end KeychainProblem
