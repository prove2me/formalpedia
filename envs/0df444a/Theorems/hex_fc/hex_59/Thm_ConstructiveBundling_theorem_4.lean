-- Prove2me | Theorems.hex_fc.hex_59.Thm_ConstructiveBundling_theorem_4
-- name    : ConstructiveBundling.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:40.497393+00:00
-- url     : https://prove2.me/theorems/fc59e2e9-8459-5cae-8069-54b75ec30867
-- title:
--   Theorem 4 — tree bundling via a least-favorite good
-- statement:
--   Suppose conditions 1 and 2 of Proposition 5, Assumptions 1 and 2, and $v(b_1, \overline t) < v(b_2, \overline t)$ for all $b^{root} \subseteq b_1 \subsetneq b_2 \subseteq b^*$ hold. If there is a least-favorite good $i$ and the branching condition (Appendix D.3) holds, then the minimal optimal menu is a tree menu; in particular it contains $b^{root}$, $b^{root} \cup \{i\}$, $b^* \setminus \{i\}$ and $b^*$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: Definition 5: Q(b) = 1 − F(t_b) with ϕ(b, t_b) = 0 → Q with Q(b) = 1 − F(t_b) for every non-empty b, where t_b is the unique zero of ϕ(b, ·) in T; Q(∅) unconstrained; reason: the definition presupposes that t_b exists and is unique (p. 16, uniqueness under strict single-crossing); Q(∅) is undefined since ϕ(∅, ·) ≡ 0
--   - reading: {b^root} = argmax_b̃ Q(b̃) → b^root ≠ ∅ and Q(b) < Q(b^root) for every non-empty b ≠ b^root; reason: Q is defined on non-empty bundles only
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 4, p. 19, PDF p. 21

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree

namespace ConstructiveBundling

/-- **Theorem 4** (arXiv:2502.07863v4, Theorem 4, p. 19). Suppose conditions 1 and 2 of Proposition 5,
Assumptions 1 and 2, and the assumption that for any `b₁, b₂` with `b^root ⊆ b₁ ⊊ b₂ ⊆ b*`,
`v(b₁, t̄) < v(b₂, t̄)` hold. If there exists a least-favorite good `i` and the branching condition
(Appendix D.3) holds, then the minimal optimal menu is a tree menu. In particular, it contains
`{b^root, b^root ∪ {i}, b* \ {i}, b*}`. "The minimal optimal menu": a minimal optimal menu of (MP)
exists and every one has these properties. The standing assumptions of Section 2 are in force. -/
theorem theorem_4 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (Q : Bundle n → ℝ) (hQ : IsSoldAloneQuantity tlo thi f v Q) (broot : Bundle n) (hroot : RootConditions thi v Q broot)
    (hv : ∀ b1 b2 : Bundle n, broot ⊆ b1 → b1 ⊂ b2 → v b1 thi < v b2 thi)
    (i : Fin n) (hi : IsLeastFavoriteGood thi v broot i)
    (hbranch : BranchingCondition (fun b => virtualValue tlo thi f v b thi)
      (fun b => virtualValue tlo thi f v b tlo) broot i) :
    (∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M →
        IsTreeMenu M ∧ broot ∈ M ∧ insert i broot ∈ M ∧ Finset.univ \ {i} ∈ M ∧
          Finset.univ ∈ M := by sorry

end ConstructiveBundling
