-- Prove2me | Theorems.hex_fc.hex_eb.Thm_ConstructiveBundling_proposition_6
-- name    : ConstructiveBundling.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:52.393356+00:00
-- url     : https://prove2.me/theorems/fceb3dfe-502b-54cb-a153-5db69a9ca572
-- title:
--   Proposition 6 — root conditions via the partial union quantity condition
-- statement:
--   Suppose Assumptions 1, 2 and $v(b, \overline t) < v(b', \overline t)$ for all $b \subsetneq b'$ hold. If there is $b^{root}$ with (1) $\{b^{root}\} = \arg\max_{\tilde b} Q(\tilde b)$ and (2) $Q(b \cup b^{root}) \ge \min\{Q(b), Q(b^{root})\}$ for every $b \not\supseteq b^{root}$, then the minimal optimal menu is a tree menu or a nested menu. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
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
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 6, p. 17, PDF p. 19

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree

namespace ConstructiveBundling

/-- **Proposition 6** (arXiv:2502.07863v4, Proposition 6, p. 17). Suppose Assumptions 1, 2, and the
assumption that for any `b ⊊ b′`, `v(b, t̄) < v(b′, t̄)` hold. The minimal optimal menu is either a tree
menu or a nested menu if there exists `b^root ∈ B` such that (1) `{b^root} = argmax_{b̃} Q(b̃)` and
(2) for any `b ⊉ b^root`, `Q(b ∪ b^root) ≥ min{Q(b), Q(b^root)}`. The argmax ranges over the non-empty
bundles (on which `Q` is defined). The standing assumptions of Section 2 are in force. -/
theorem proposition_6 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (hv : ∀ b b' : Bundle n, b ⊂ b' → v b thi < v b' thi)
    (Q : Bundle n → ℝ) (hQ : IsSoldAloneQuantity tlo thi f v Q) (broot : Bundle n)
    (h1 : broot ≠ ∅ ∧ ∀ b : Bundle n, b ≠ ∅ → b ≠ broot → Q b < Q broot)
    (h2 : ∀ b : Bundle n, ¬ broot ⊆ b → min (Q b) (Q broot) ≤ Q (b ∪ broot)) :
    (∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M → IsTreeMenu M ∨ IsNestedMenu M := by sorry

end ConstructiveBundling
