-- Prove2me | Theorems.hex_e9.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s10
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1003_s10
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T11:58:39.171442+00:00
-- url     : https://prove2.me/theorems/e9fccf6d-bb7b-4b13-8053-f09443cff74f
-- title:
--   Hlawka positive-tail refinement 11 near exponent four
-- statement:
--   Let $p\in[8195/2048,2049/512]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=29353803/20000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(5581/50000)M_i$ and $(6981/50000)M_i$. Then every pair tail lies between $(11163/100000)M_i$ and $(6981/50000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1003_s10 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8195/2048 : ℝ) ≤ p) (hpb : p ≤ (2049/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29353803/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6981/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5581/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11163/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (6981/50000 : ℝ)*pair X i i := by sorry
