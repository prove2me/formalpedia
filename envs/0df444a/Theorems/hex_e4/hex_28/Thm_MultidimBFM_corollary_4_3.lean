-- Prove2me | Theorems.hex_e4.hex_28.Thm_MultidimBFM_corollary_4_3
-- name    : MultidimBFM.corollary_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:24.072703+00:00
-- url     : https://prove2.me/theorems/e4289af7-b08a-5318-bfbb-b0f9dbc56586
-- title:
--   Corollary 4.3 — Pr[V*₂ ≥ OPT_Alg/2, V*₂ ≥ V*₁ ≥ OPT_Bench/4] ≥ 1/4
-- statement:
--   Let $v:2^U\to\mathbb R_+$ be a subadditive valuation and $c$ a profile of monotone normalized costs, $B\ge0$. For the uniformly random split,
--   $$\Pr\Big[V^*_2\ge\tfrac12\mathrm{OPT}_{Alg}(v,B,c),\ \ V^*_2\ge V^*_1\ge\tfrac14\mathrm{OPT}_{Bench}(v,B,c)\Big]\ge\tfrac14.$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: budget B → 0 ≤ B; reason: nondegeneracy: for B < 0 no set is affordable and the maxima defining opt_i / OPT_Alg range over an empty family
--   - encoding: probability over the random partition (each player independently in N₁ or N₂ with probability 1/2) → splitProb: the number of splits ω : Fin k → Bool with the property divided by 2^k; reason: the same uniform distribution
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Corollary 4.3, p. 16, PDF 17

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition

namespace MultidimBFM

/-- **Corollary 4.3** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Corollary 4.3, p. 16, PDF 17). Let `v : 2^U → ℝ₊` be subadditive.
Then `Pr[V*₂ ≥ OPT_Alg(v,B,c)/2, V*₂ ≥ V*₁ ≥ OPT_Bench(v,B,c)/4] ≥ 1/4`.

**Formalization Note.** `V*_j = vStar … (U_j)`; the probability is over the uniformly random
split of the `k ≥ 1` players. `B ≥ 0` makes every maximum range over a nonempty family. -/
theorem corollary_4_3 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hsub : IsSubadditive v) (B : ℝ) (hB : 0 ≤ B) :
    1 / 4 ≤ splitProb (fun ω =>
      optAlg owner v B c / 2 ≤ vStar owner v B c (U2 owner ω) ∧
        vStar owner v B c (U1 owner ω) ≤ vStar owner v B c (U2 owner ω) ∧
        optBench owner v B c / 4 ≤ vStar owner v B c (U1 owner ω)) := by sorry

end MultidimBFM
