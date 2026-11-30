-- Prove2me | Theorems.hex_ec.hex_4d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_steep
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.steep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:11.744812+00:00
-- url     : https://prove2.me/theorems/ec4d3847-b055-5d1b-8ff2-9eeabb2a31e2
-- title:
--   Steep mesa pieces under perturbation
-- statement:
--   **Statement (steep pieces).** Let $V$ satisfy `PieceHyp` (parameters $n\ge1$, $m$, $\Gamma$, section start $P$, residual variables $v_0,v_1$). Write $N=2^n-1$ and suppose $V_{P+m+1}=y_c$ and $V_{v_j}=\tfrac14+R_j/2^{n+1}+E_j$. Then the four steep pieces are
--   $$V_{P+m+2}=T\Big(y_c-\tfrac{\Gamma(2R_0-1)}{N}+\tfrac{\Gamma}{2N}-\tfrac{\Gamma 2^{n+2}}{N}E_0+\pi_{P+m}\Big),\qquad V_{P+m+3}=T\Big(y_c-\tfrac{\Gamma(2R_1-1)}{N}+\tfrac{\Gamma}{2N}-\tfrac{\Gamma 2^{n+2}}{N}E_1+\pi_{P+m+1}\Big),$$
--   $$V_{P+m+4}=T\Big(y_c+\tfrac{\Gamma(2R_0-1)}{N}+\tfrac{\Gamma}{2N}+\tfrac{\Gamma 2^{n+2}}{N}E_0+\pi_{P+m+2}\Big),\qquad V_{P+m+5}=T\Big(y_c+\tfrac{\Gamma(2R_1-1)}{N}+\tfrac{\Gamma}{2N}+\tfrac{\Gamma 2^{n+2}}{N}E_1+\pi_{P+m+3}\Big),$$
--   with $T=T_{[0,1]}$. These are the right, top, left and bottom pieces of the FGHS25 mesa, which have slope $\Gamma$ in the residual coordinates.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 5.1 (p.32), construction in Sections 5.1-5.3 (p.34-44). Sub-lemma of the formalized proof of Lemma 5.1 (own decomposition of the construction).

import Mathlib
import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem steep (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (yc R0 R1 E0 E1 : ℝ)
    (hc : V (P + m + 1) = yc) (h0 : V v0 = 1 / 4 + R0 / 2 ^ (n + 1) + E0)
    (h1 : V v1 = 1 / 4 + R1 / 2 ^ (n + 1) + E1) :
    V (P + m + 2) = clip (yc - Γ * (2 * R0 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (-(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E0 + π (P + m))) ∧
    V (P + m + 3) = clip (yc - Γ * (2 * R1 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (-(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E1 + π (P + m + 1))) ∧
    V (P + m + 4) = clip (yc + Γ * (2 * R0 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E0 + π (P + m + 2))) ∧
    V (P + m + 5) = clip (yc + Γ * (2 * R1 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E1 + π (P + m + 3))) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
