-- Prove2me | Theorems.hex_de.hex_10.Thm_BlackBoxContracts_theorem_5_2
-- name    : BlackBoxContracts.theorem_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:43.738481+00:00
-- url     : https://prove2.me/theorems/de1061aa-17d8-552d-9963-dc3c0ee21012
-- title:
--   Theorem 5.2 (Supermodular Rewards, General Actions) (corrected: supermodular with j ∉ S') — no gap between the best CE and the best PNE
-- statement:
--   Arbitrary action sets; $f\ge0$ normalized, monotone and supermodular; $c_j\ge0$. (1) For every contract $\alpha$ and every correlated equilibrium $D$ of $\alpha$ there are a contract $\alpha'$ and a PNE $S'$ of $\alpha'$ with $u_P(S',\alpha')\ge u_P(D,\alpha)$. (2) $\sup\{u_P(D,\alpha):\alpha\text{ contract},\ D\text{ CE of }\alpha\}=\sup\{u_P(S,\alpha):\alpha\text{ contract},\ S\text{ PNE of }\alpha\}$.
--
--   Differences from the source:
--   - reading: the theorem's sentence names no reward class → supermodular rewards; reason: the theorem's title, Section 5 'Supermodular Rewards' and the introduction (p. 6)
--   - correction: supermodular: f(j | S) ≤ f(j | S') for S ⊆ S' and any j ∈ A (p. 12) → the same inequality for every j ∉ S' (IsSupermodular); reason: with j ∈ S' ∖ S the printed version forces f(j | S) ≤ 0, so a monotone f would be constant; Table 5 (p. 23), which the paper calls supermodular, violates it (f(2 | ∅) = 1 > f(2 | {1,2}) = 0); j ∉ S' is the standard definition the proofs use (p. 21: f(i | S ∖ {i}) ≤ f(i | S' ∖ {i}))
--   - reading: no gap between the principal's utility under the best CE and the best PNE → every contract and CE are matched by a contract and a PNE with at least the same principal utility, and the two suprema (over contracts) are equal; reason: the proof gives the pointwise form; the equality of suprema is the literal statement (both sets are nonempty and bounded above by f(A))
--   - encoding: agents [n] and actions A = [m] → finite types ι, T with owner : T → ι (Fin n, Fin m in the algorithmic part); reason: relabeling; same instances
-- source:
--   arXiv:2511.19358v1, Theorem 5.2 (Supermodular Rewards, General Actions), p. 22

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Theorem 5.2 (Supermodular Rewards, General Actions)** (arXiv:2511.19358v1, p. 22). There exists
no gap between the utility of the principal under the best CE and the best PNE.

Arbitrary action sets; the reward is non-negative, normalized, monotone and supermodular (Section 5;
`j ∉ S'` in the definition), costs are non-negative. Two conjuncts:
1. every contract `α` and correlated equilibrium `D` of `α` are matched by a contract `α'` and a PNE
   `S'` of `α'` with `u_P(S', α') ≥ u_P(D, α)`;
2. the best values agree: `sup {u_P(D, α) : α contract, D CE of α} =
   sup {u_P(S, α) : α contract, S PNE of α}`. -/
theorem theorem_5_2 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ)
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsup : IsSupermodular f)
    (hc : ∀ j, 0 ≤ c j) :
    (∀ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α → (Model.additive owner f c).IsCE α D →
      ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
        (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S') ∧
    sSup {u : ℝ | ∃ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α ∧
        (Model.additive owner f c).IsCE α D ∧ u = (Model.additive owner f c).principalUtilD α D} =
      sSup {u : ℝ | ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧
        (Model.additive owner f c).IsPNE α S ∧ u = (Model.additive owner f c).principalUtil α S} := by sorry

end BlackBoxContracts
