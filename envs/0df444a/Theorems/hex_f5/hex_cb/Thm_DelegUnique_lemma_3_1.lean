-- Prove2me | Theorems.hex_f5.hex_cb.Thm_DelegUnique_lemma_3_1
-- name    : DelegUnique.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:32.59515+00:00
-- url     : https://prove2.me/theorems/f5cb314b-2418-5230-bddd-af7b2cdf62f7
-- title:
--   Lemma 3.1 — the self-enforcing profile of an enforcement game is its unique IRCP
-- statement:
--   For every finite enforcement game $H = (A, v)$ with self-enforcing profile $a^*$: $\mathrm{IRCP}(H) = \{\delta_{a^*}\}$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Lemma 3.1, p. 13

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Lemma 3.1** (arXiv:2602.21470v1, p. 13). In an enforcement game `H = (A, v)` the
self-enforcing profile `a*` is the unique IRCP: `IRCP(H) = {δ_{a*}}`. -/
theorem lemma_3_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) (hv : IsEnforcementGame v aStar) :
    IRCP v = {pureDist aStar} := by sorry

end DelegUnique
