-- Prove2me | Theorems.hex_f6.hex_31.Thm_ConstructiveBundling_proposition_2
-- name    : ConstructiveBundling.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:03.727486+00:00
-- url     : https://prove2.me/theorems/f631269d-7731-5889-b28e-a4cb9b27f19e
-- title:
--   Proposition 2 — minimal optimal menus of (UE) are the stable sets of very weak dominance; uniqueness
-- statement:
--   Suppose Assumption 2 holds. A menu $\{b_1,\dots,b_m\}$ is a minimal optimal menu of (UE) if and only if (1) any very weakly dominated bundle $b \in B$, in particular any $b \in B \setminus \{b_1,\dots,b_m\}$, is very weakly dominated by a convex combination of $b_1, \dots, b_m$, and (2) no $b_i$ is very weakly dominated. In addition, the minimal optimal menu of (UE) is unique. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: menu of (UE): a set of bundles obtained by picking a bundle from argmax_b ϕ(b, t) for each t → M ⊆ B containing a maximizer of ϕ(·, t) for every t ∈ T; reason: the minimal such sets are exactly the minimal ranges of argmax selections
--   - reading: "any very weakly dominated bundle, in particular, any b ∈ B \ {b_1,…,b_m}" → two conjuncts over deterministic bundles: every very weakly dominated b ∈ B, and every excluded b, is very weakly dominated by a lottery supported on the menu; reason: "bundle" is a deterministic b ∈ B, as in "in particular any b ∈ B \ {…}"; the stochastic reading makes the "only if" direction false (DISPROOF.md §2: n = 2, ϕ({1}) = ½ϕ({1,2}), the lottery ½∅ + ½{1,2} is dominated by {1} but by no other lottery on the menu {∅, {1,2}})
--   - reading: "the minimal optimal menu for problem (UE) is unique" → any two minimal optimal menus of (UE) are equal; reason: uniqueness
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 2, p. 10, PDF p. 12

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope

namespace ConstructiveBundling

/-- **Proposition 2** (arXiv:2502.07863v4, Proposition 2, p. 10). Suppose Assumption 2 holds.
`{b₁, …, b_m} ∈ 2^B` is a minimal optimal menu for problem (UE) if and only if
(1) any very weakly dominated bundle `b ∈ B`, in particular any `b ∈ B \ {b₁, …, b_m}`, is very weakly
dominated by a convex combination of `b₁, …, b_m`, and (2) no `bᵢ` is very weakly dominated.
In addition, the minimal optimal menu for problem (UE) is unique. The standing assumptions of
Section 2 are in force. -/
theorem proposition_2 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) :
    (∀ M : Finset (Bundle n), IsMinimalOptimalMenuUE tlo thi f v M ↔
      (((∀ b : Bundle n, VeryWeaklyDominated tlo thi f v (pointMass b) →
            VeryWeaklyDominatedBy tlo thi f v M (pointMass b)) ∧
          ∀ b : Bundle n, b ∉ M → VeryWeaklyDominatedBy tlo thi f v M (pointMass b)) ∧
        ∀ b ∈ M, ¬ VeryWeaklyDominated tlo thi f v (pointMass b))) ∧
      ∀ M M' : Finset (Bundle n), IsMinimalOptimalMenuUE tlo thi f v M → IsMinimalOptimalMenuUE tlo thi f v M' → M = M' := by sorry

end ConstructiveBundling
