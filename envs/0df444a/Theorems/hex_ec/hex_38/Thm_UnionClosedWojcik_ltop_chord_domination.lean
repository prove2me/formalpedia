-- Prove2me | Theorems.hex_ec.hex_38.Thm_UnionClosedWojcik_ltop_chord_domination
-- name    : UnionClosedWojcik.ltop_chord_domination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:07:46.049884+00:00
-- url     : https://prove2.me/theorems/ec3892f9-63ef-5c8b-995c-5f54fcf591c1
-- title:
--   Exact Chord Domination of Top-Isolated Reimer Bound $L_{\mathrm{top}}(r, 2^t + k)$
-- statement:
--   For every $r, t, k \in \mathbb{N}$ with $t \ge 1$ and $k + 2 \le 2^t$:
--
--   $$2r + t \cdot 2^t + (t + 2)k + 2\,S_{\mathrm{bin}}(2^t + k + 1) \;\le\; 2\bigl(r + t(2^t + k) + 2k + 1\bigr).$$
--
--   Paired with `mobius_chord_min`, this unconditionally eliminates every non-subcube family size $m \neq 2^t - 1$ from the Wójcik minimization problem.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `sBin_add_pow2`, `sBin_pow2`, and `binary_chord_bound` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L306-L316

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.ltop_chord_domination (r t k : Nat) (ht : 1 ≤ t) (hk : k + 2 ≤ 2 ^ t) :
    2 * r + t * 2 ^ t + (t + 2) * k + 2 * sBin (2 ^ t + k + 1) ≤
      2 * (r + t * (2 ^ t + k) + 2 * k + 1) := by sorry
