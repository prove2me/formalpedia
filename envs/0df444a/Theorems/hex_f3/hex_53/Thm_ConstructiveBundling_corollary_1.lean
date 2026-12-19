-- Prove2me | Theorems.hex_f3.hex_53.Thm_ConstructiveBundling_corollary_1
-- name    : ConstructiveBundling.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:04.178483+00:00
-- url     : https://prove2.me/theorems/f353cb26-1dbd-53ac-8517-806086dc61ae
-- title:
--   Corollary 1 — dominance checked at the endpoints (corrected: the dominating lottery differs from $b$)
-- statement:
--   Suppose Assumption 2 holds. A bundle $b \in B$ is a never strict best response if and only if there is $a \in \Delta(B)$, $a \ne b$, with $\varphi(a, \overline t) \ge \varphi(b, \overline t)$ and $\varphi(a, \underline t) \ge \varphi(b, \underline t)$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - correction: there exists a ∈ ∆(B) with ϕ(a, t̄) ≥ ϕ(b, t̄) and ϕ(a, t̲) ≥ ϕ(b, t̲) → there exists a ∈ ∆(B), a ≠ b, with the same two inequalities; reason: as printed, a = b always qualifies, so every bundle would be a never strict best response; false for n = 1, T = [0, 1], uniform F, v({1}, t) = t (ϕ({1}, t) = 2t − 1, so (S1), (S2) and Assumption 2 hold), where {1} is the strict best response at t̄ (ϕ({1}, 1) = 1 > 0 = ϕ(∅, 1)). The proof (via Proposition 1 and Definition 1) uses a ≠ b. See DISPROOF.md
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Corollary 1, p. 11, PDF p. 13

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

namespace ConstructiveBundling

/-- **Corollary 1** (arXiv:2502.07863v4, Corollary 1, p. 11; corrected). Suppose Assumption 2 holds.
`b ∈ B` is a never strict best response if and only if there exists `a ∈ ∆(B)`, `a ≠ b`, such that
`ϕ(a, t̄) ≥ ϕ(b, t̄)` and `ϕ(a, t̲) ≥ ϕ(b, t̲)`.

**Formalization Note** The printed statement omits `a ≠ b`; with `a = b` allowed its right-hand side
always holds, so `a ≠ b` (as in Definition 1) is required. The standing assumptions of Section 2 are
in force. -/
theorem corollary_1 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) (b : Bundle n) :
    NeverStrictBestResponse tlo thi f v b ↔
      ∃ a ∈ stdSimplex ℝ (Bundle n), a ≠ pointMass b ∧ virtualValue tlo thi f v b thi ≤ lotteryVirtualValue tlo thi f v a thi ∧
        virtualValue tlo thi f v b tlo ≤ lotteryVirtualValue tlo thi f v a tlo := by sorry

end ConstructiveBundling
