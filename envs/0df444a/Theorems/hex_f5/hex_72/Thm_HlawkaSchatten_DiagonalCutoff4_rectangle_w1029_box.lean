-- Prove2me | Theorems.hex_f5.hex_72.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1029_box
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1029_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:36:27.836987+00:00
-- url     : https://prove2.me/theorems/f5725f33-428f-47d2-bd35-837b9ba0faa8
-- title:
--   Hlawka positive-tail coordinate box near exponent four
-- statement:
--   Let $p\in[8221/2048,4111/1024]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=147273791/100000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(14/125)M_i$ and $(13979/100000)M_i$. Then $-62223/100000\le X_{ii}\le-59213/100000$ and $15891/20000\le X_{ji}\le20717/25000$ for $j\ne i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1029_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147273791/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13979/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (14/125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59213/100000 : ℝ) else (15891/20000 : ℝ) ≤ X j i ∧ X j i ≤ (20717/25000 : ℝ) := by sorry
