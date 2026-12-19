-- Prove2me | Theorems.hex_e4.hex_4f.Thm_ConstructiveBundling_proposition_8
-- name    : ConstructiveBundling.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:34.865485+00:00
-- url     : https://prove2.me/theorems/e44f0a80-43a5-54c7-b198-eea35cb2bb0f
-- title:
--   Proposition 8 — SCD⋆ plus a constant difference implies MD⋆
-- statement:
--   If $\varphi$ satisfies Assumption 2 and there are $a_0, a_0' \in \Delta(B)$ and $c \ne 0$ with $\varphi(a_0,t) - \varphi(a_0',t) = c$ for all $t$, then $\varphi$ satisfies Assumption 3. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 8, OA p. 5, PDF p. 51

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

namespace ConstructiveBundling

/-- **Proposition 8** (arXiv:2502.07863v4, Proposition 8, OA p. 5). If `ϕ` satisfies (1) Assumption 2,
and (2) there exist `a₀, a′₀ ∈ ∆(B)` and `c ∈ ℝ \ {0}` such that for any `t`,
`ϕ(a₀, t) − ϕ(a′₀, t) = c`, then `ϕ` satisfies Assumption 3. The standing assumptions of Section 2 are
in force. -/
theorem proposition_8 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (h : ∃ a0 ∈ stdSimplex ℝ (Bundle n), ∃ a0' ∈ stdSimplex ℝ (Bundle n), ∃ c : ℝ, c ≠ 0 ∧
      ∀ t ∈ (typeSpace tlo thi), lotteryVirtualValue tlo thi f v a0 t - lotteryVirtualValue tlo thi f v a0' t = c) :
    Assumption3 tlo thi f v := by sorry

end ConstructiveBundling
