-- Prove2me | Theorems.hex_dc.hex_d8.Thm_UnionClosedWojcik_pow2_packing_list
-- name    : UnionClosedWojcik.pow2_packing_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:07:30.347982+00:00
-- url     : https://prove2.me/theorems/dcd825a3-b9c4-58bc-a1ec-0122073b38ef
-- title:
--   Logarithm-Free Integer Power-of-Two Packing Lemma (Theorem 2.1(a))
-- statement:
--   Let $r, t, k \in \mathbb{N}$ with $t < r$ and $k < 2^t$, and let `ds : List Nat` be any list of length $m = 2^t + k$ satisfying the power-of-two packing constraint $\mathrm{sumPow2}(ds) \le 2^r - 1$. Then the total exponent sum satisfies the exact logarithm-free packing bound:
--
--   $$\mathrm{sumExp}(ds) + 2k + 1 \;\le\; (2^t + k)(r - t).$$
--
--   This replaces real logarithms in Reimer's average-set-size packing argument with exact discrete convexity over $\mathbb{N}$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `sumPow2_supporting_line` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L221-L252

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.pow2_packing_list (r t k : Nat) (ht : t < r) (_hk : k < 2 ^ t)
    (ds : List Nat) (hlen : ds.length = 2 ^ t + k) (hpack : sumPow2 ds ≤ 2 ^ r - 1) :
    sumExp ds + 2 * k + 1 ≤ (2 ^ t + k) * (r - t) := by sorry
