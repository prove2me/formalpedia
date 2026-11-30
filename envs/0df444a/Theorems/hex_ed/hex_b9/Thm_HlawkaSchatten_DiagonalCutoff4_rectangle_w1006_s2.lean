-- Prove2me | Theorems.hex_ed.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1006_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1006_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:48:38.58699+00:00
-- url     : https://prove2.me/theorems/edb9c9e2-572e-48bc-9c4d-fe25f6f92a80
-- title:
--   Hlawka positive-tail refinement 3 near exponent four
-- statement:
--   Let $p\in[4099/1024,8199/2048]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=146827231/100000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(977/20000)M_i$ and $(21057/100000)M_i$. Then every pair tail lies between $(4211/50000)M_i$ and $(16931/100000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1006_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4099/1024 : ℝ) ≤ p) (hpb : p ≤ (8199/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (146827231/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (21057/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (977/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (4211/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16931/100000 : ℝ)*pair X i i := by sorry
