-- Prove2me | Theorems.hex_f0.hex_f9.Thm_NoLowDegTest_corollary_3_14
-- name    : NoLowDegTest.corollary_3_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:46.327779+00:00
-- url     : https://prove2.me/theorems/f0f9bf40-80d6-50ee-89d6-3e423ee7d850
-- title:
--   Corollary 3.14 — $\sqrt{1-p^t_{\mathrm{decode}}(\mathrm{RM}_q[m,2d+1]^\perp)^2}\le\sqrt{2tq^{r-m}}$
-- statement:
--   Let $q$ be prime, $m\ge1$, $0\le d\le\lfloor(m(q-1)-2)/2\rfloor$ and $0\le r\le m$. Let $C=\mathrm{RM}_q[m,2d+1]$, $t\le D_{d,q}(r)$ and $e_t\sim\mathcal E^t_{q^m,q}$. Then $\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2}\le\sqrt{2tq^{r-m}}$.
--
--   Differences from the source:
--   - encoding: p^t_decode(V) = Σ_s max_{x : Px = s} Pr[e_t = x] for a parity-check matrix P of V (Definition 3.1) → Σ_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|; reason: the syndrome classes of P are the cosets of V = ker P, each summed |V| times; the value does not depend on P
--   - encoding: d ≤ ⌊(m(q−1)−2)/2⌋ → 2d + 2 ≤ m(q−1); reason: equivalent for natural numbers
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Corollary 3.14, p. 16

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Corollary 3.14, arXiv:2608.00265v1, p. 16 (proved on p. 30): let `q` be prime, `m ≥ 1`,
`0 ≤ d ≤ ⌊(m(q−1)−2)/2⌋`, `0 ≤ r ≤ m`, `C = RM_q[m, 2d+1]`, `t ≤ D_{d,q}(r)` and
`e_t ∼ E^t_{q^m,q}`. Then `√(1 − p^t_decode(C^⊥)²) ≤ √(2tq^{r−m})`. -/
theorem corollary_3_14 {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ)
    (hd : 2 * d + 2 ≤ m * (q - 1)) (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    Real.sqrt (1 - pDecode t (dualCode (RM q m ((2 * d + 1 : ℕ) : ℤ))) ^ 2) ≤
      Real.sqrt (2 * (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m)) := by sorry

end NoLowDegTest
