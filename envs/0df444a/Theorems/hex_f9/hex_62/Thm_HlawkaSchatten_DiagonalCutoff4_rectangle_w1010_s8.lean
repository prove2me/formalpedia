-- Prove2me | Theorems.hex_f9.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1010_s8
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1010_s8
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:59:28.331736+00:00
-- url     : https://prove2.me/theorems/f9625395-d5ed-4dfc-9536-e2cbed330f21
-- title:
--   Hlawka positive-tail refinement 9 near exponent four
-- statement:
--   Let $p\in[4101/1024,8203/2048]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=4590777/3125000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(11169/100000)M_i$ and $(1397/10000)M_i$. Then every pair tail lies between $(2793/25000)M_i$ and $(13967/100000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1010_s8 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4101/1024 : ℝ) ≤ p) (hpb : p ≤ (8203/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4590777/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1397/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11169/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (13967/100000 : ℝ)*pair X i i := by sorry
