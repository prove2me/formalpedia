-- Prove2me | Theorems.hex_f4.hex_d4.Thm_ConstructiveBundling_proposition_12
-- name    : ConstructiveBundling.proposition_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:12.654964+00:00
-- url     : https://prove2.me/theorems/f4d42a2b-083e-5192-943d-b4194170aa0b
-- title:
--   Proposition 12 — the equivalence under bundle-versus-lottery single-crossing
-- statement:
--   If for any $b \in B$ and $a \in \Delta(B)$, $\varphi(b,t) - \varphi(a,t)$ is single-crossing in $t$, then $b \in B$ is a never strict best response if and only if $b$ is very weakly dominated. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 12, OA p. 24, PDF p. 70

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

namespace ConstructiveBundling

/-- **Proposition 12** (arXiv:2502.07863v4, Proposition 12, OA p. 24). If for any `b ∈ B`, `a ∈ ∆(B)`,
`ϕ(b, t) − ϕ(a, t)` is single-crossing in `t`, then `b ∈ B` is a never strict best response if and only
if `b` is very weakly dominated. The standing assumptions of Section 2 are in force. -/
theorem proposition_12 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (h : ∀ b : Bundle n, ∀ a ∈ stdSimplex ℝ (Bundle n),
      SingleCrossingOn (fun t => virtualValue tlo thi f v b t - lotteryVirtualValue tlo thi f v a t) (typeSpace tlo thi))
    (b : Bundle n) :
    NeverStrictBestResponse tlo thi f v b ↔ VeryWeaklyDominated tlo thi f v (pointMass b) := by sorry

end ConstructiveBundling
