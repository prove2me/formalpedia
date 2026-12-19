-- Prove2me | Theorems.hex_ee.hex_fe.Thm_DelegUnique_equivalence_4_3
-- name    : DelegUnique.equivalence_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:30.259858+00:00
-- url     : https://prove2.me/theorems/eefeaa17-8ed3-5181-ba8b-5a4b83bbb04d
-- title:
--   Section 4, p. 18, (4.3) — a* is the unique CCE of G iff it is the unique IRCP of G'
-- statement:
--   For every finite game $G = (A, u)$ and every profile $a^*$: $\mathrm{CCE}(G) = \{\delta_{a^*}\}$ if and only if $\mathrm{IRCP}(G') = \{\delta_{a^*}\}$, where $G' = (A, u')$ and $u'_i(a) = u_i(a) - u_i(a^*_i, a_{-i})$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, p. 18, (4.3)

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Equivalence (4.3)** (arXiv:2602.21470v1, Section 4, p. 18). For every profile `a*`, `δ_{a*}` is
the unique CCE of `G = (A, u)` if and only if it is the unique IRCP of `G' = (A, u')` with
`u'_i(a) = u_i(a) − u_i(a*_i, a_{-i})`. -/
theorem equivalence_4_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) :
    CCE u = {pureDist aStar} ↔ IRCP (transformedGame u aStar) = {pureDist aStar} := by sorry

end DelegUnique
