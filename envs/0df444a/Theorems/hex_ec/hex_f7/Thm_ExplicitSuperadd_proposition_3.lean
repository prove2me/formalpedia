-- Prove2me | Theorems.hex_ec.hex_f7.Thm_ExplicitSuperadd_proposition_3
-- name    : ExplicitSuperadd.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:34.309981+00:00
-- url     : https://prove2.me/theorems/ecf7fd97-6f70-518a-ac0b-f1d02268836a
-- title:
--   Proposition 3: $\operatorname{Tr}F/n\le(2\lceil\sqrt{C_1}k\rceil)^{k(k-1)}\big((\sqrt{C_1}\Delta_r/C_2)^{2L}+\frac{B_L}{Q}(\sqrt{C_1k(k-1)}/C_2)^{2L}\big)$
-- statement:
--   For any $r\ge1$, $M\ge2$ and $L\ge1$, assume
--
--   - $C_1>2$, $C_2>\sqrt{C_1}\Delta_r$, $\Delta_r:=\sqrt{(M+9)^r-M^r}$;
--   - $Q=2^q>B_L$, $B_L:=(4M-1)^{4L}+1$.
--
--   Set $k=M^r$, $n=Q^{2r}$, $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$ ($I\in[M]^r$), $F=\sum_{V\in\mathcal W_k}(A(V)/(C_2k))^{2L}$. Then
--
--   $$\frac{\operatorname{Tr}F}{n}\le\Big(2\big\lceil\sqrt{C_1}k\big\rceil\Big)^{k(k-1)}\times\left(\Big(\frac{\sqrt{C_1}\Delta_r}{C_2}\Big)^{2L}+\frac{B_L}{Q}\Big(\frac{\sqrt{C_1k(k-1)}}{C_2}\Big)^{2L}\right).\qquad(54)$$
--
--   Differences from the source:
--   - encoding: I ∈ [M]^r, ℂ^n = (ℂ^Q ⊗ ℂ^Q)^{⊗r} → I : Fin r → Fin M; ℂ^n indexed by Fin r → ZMod Q × ZMod Q; reason: relabelling only
--   - encoding: Tr F → Re Tr F; reason: F ≥ 0, so Tr F is real
--   - encoding: F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L} → a finsum over the set W_k; reason: W_k is finite, so the finsum is the ordinary finite sum
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Proposition 3, p. 7 (PDF 12)

import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Proposition 3, arXiv:2609.26743v2, Supplement p. 7 (PDF 12).
For any `r ≥ 1`, `M ≥ 2` and `L ≥ 1`, assume `C₁ > 2`, `C₂ > √C₁ Δ_r` with `Δ_r = √((M+9)^r − M^r)`,
and `Q = 2^q > B_L = (4M − 1)^{4L} + 1`. Set `k = M^r`, `n = Q^{2r}`, `U_I = T_{i_1} ⊗ ⋯ ⊗ T_{i_r}`
(`I ∈ [M]^r`) and `F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L}`. Then
`Tr F / n ≤ (2⌈√C₁ k⌉)^{k(k−1)} ((√C₁ Δ_r / C₂)^{2L} + (B_L/Q) (√(C₁ k(k−1)) / C₂)^{2L})` (54). -/
theorem proposition_3 (M q r L : ℕ) (hr : 1 ≤ r) (hM : 2 ≤ M) (hL : 1 ≤ L)
    (C1 C2 : ℝ) (hC1 : 2 < C1) (hC2 : Real.sqrt C1 * DeltaR M r < C2)
    (hQ : BL M L < 2 ^ q) :
    (Fop (Uadd (2 ^ q) M r) C1 C2 L).trace.re / ((2 : ℝ) ^ q) ^ (2 * r) ≤
      (2 * (⌈Real.sqrt C1 * (M : ℝ) ^ r⌉ : ℝ)) ^ (M ^ r * (M ^ r - 1)) *
        ((Real.sqrt C1 * DeltaR M r / C2) ^ (2 * L) +
          (BL M L : ℝ) / (2 : ℝ) ^ q *
            (Real.sqrt (C1 * ((M : ℝ) ^ r * ((M : ℝ) ^ r - 1))) / C2) ^ (2 * L)) := by sorry

end ExplicitSuperadd
