-- Prove2me | Theorems.hex_f9.hex_a0.Thm_HolmesPeres2026_ex51_nondom
-- name    : HolmesPeres2026.ex51_nondom
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:35:04.397539+00:00
-- url     : https://prove2.me/theorems/f9a0f824-a8c9-5cde-8b92-4a2546232c4a
-- title:
--   Example 5.1: $\tau_L(q)$ is not stochastically monotone in $q$
-- statement:
--   For the alternating chain with $L=(3,1)$ from $A$ and $0<q<1$: $P_A(\tau_L(1)>3)=1$ and $P_A(\tau_L(q)>3)<P_A(\tau_L(1)>3)$, i.e. $P_A(\tau_L(q)\le3)>0=P_A(\tau_L(1)\le3)$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 5.1

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem ex51_nondom (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    coverTail (lazy alt 1) 0 ![3, 1] 3 = 1 ∧
      coverTail (lazy alt q) 0 ![3, 1] 3 < coverTail (lazy alt 1) 0 ![3, 1] 3 := by sorry

end HolmesPeres2026
