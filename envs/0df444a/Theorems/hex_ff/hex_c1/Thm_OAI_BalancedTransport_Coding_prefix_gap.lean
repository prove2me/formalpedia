-- Prove2me | Theorems.hex_ff.hex_c1.Thm_OAI_BalancedTransport_Coding_prefix_gap
-- name    : OAI.BalancedTransport.Coding.prefix_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:08:27.706026+00:00
-- url     : https://prove2.me/theorems/ffc15ea9-3a32-47c2-b8b4-7bc8851e81ec
-- title:
--   Gap between coding intervals of words that first differ at one letter
-- statement:
--   Fix $r>0$ and a digit map $\delta$ from an alphabet $S$ to $\mathbb R$. A word $w=a_1\cdots a_m$ has value $\mathrm{word}(w)=\sum_{i=1}^mr^i\delta(a_i)$, its prefixed points are $P_w(z)=\mathrm{word}(w)+r^mz$, and its coding interval is $I(w)=[\mathrm{word}(w),\mathrm{word}(w)+r^m]$. Assume $r>0$, $\delta\ge0$ and $r(\delta(a)+1)\le1$ for every letter $a$. Let $p,u,v$ be words and $a,b$ letters. If $x\in I(p\,a\,u)$ and $y\in I(p\,b\,v)$, then
--   $$
--   y-x\ge r^{|p|+1}\bigl(\delta(b)-\delta(a)-1\bigr).
--   $$
--
--   If the digits of distinct letters differ by more than $1$, the coding intervals of words that first differ after the common prefix $p$ are therefore disjoint.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/PrefixCoding.lean#L316-L335

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding

open OAI OAI.BalancedTransport OAI.BalancedTransport.Coding
variable {S : Type*}
open Stream'

theorem OAI.BalancedTransport.Coding.prefix_gap {r : ℝ} (hr : 0 < r) (digit : S → ℝ)
    (hd₀ : ∀ a, 0 ≤ digit a) (hd₁ : ∀ a, r * (digit a + 1) ≤ 1)
    (p u v : List S) (a b : S) {x y : ℝ}
    (hx : x ∈ interval r digit (p ++ a :: u))
    (hy : y ∈ interval r digit (p ++ b :: v)) :
    r ^ (p.length + 1) * (digit b - digit a - 1) ≤ y - x := by sorry
