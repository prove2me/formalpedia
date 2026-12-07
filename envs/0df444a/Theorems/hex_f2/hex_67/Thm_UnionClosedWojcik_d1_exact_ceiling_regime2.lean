-- Prove2me | Theorems.hex_f2.hex_67.Thm_UnionClosedWojcik_d1_exact_ceiling_regime2
-- name    : UnionClosedWojcik.d1_exact_ceiling_regime2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:08:08.070928+00:00
-- url     : https://prove2.me/theorems/f2678fb0-7817-5f47-9bc1-330106bd4393
-- title:
--   Exact Integer Ceiling Closure for Single-Fiber Case $d = 1$ (Regime 2)
-- statement:
--   Whenever $2r \le 2^{s+1} + (s + 1)$ (with $t = s + 1$), the exact integer ceiling $r + t \cdot 2^{t-1} - \lfloor (t+1)/2 \rfloor$ satisfies the cleared-denominator density bound against $f_r(s)$:
--
--   $$\mathrm{subcubeNum2}(r, s) \cdot 2^{s+1} + 2\left\lfloor\frac{s + 2}{2}\right\rfloor (2^s + 1) \;\le\; \bigl(2r + (s+1)2^{s+1}\bigr)(2^s + 1).$$
--
--   **Formalization Note** Exact integer arithmetic over `Nat` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L466-L519

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.d1_exact_ceiling_regime2 (r s : Nat) (hr : 2 * r ≤ 2 ^ (s + 1) + (s + 1)) :
    subcubeNum2 r s * 2 ^ (s + 1) + 2 * ((s + 2) / 2) * (2 ^ s + 1) ≤
      (2 * r + (s + 1) * 2 ^ (s + 1)) * (2 ^ s + 1) := by sorry
