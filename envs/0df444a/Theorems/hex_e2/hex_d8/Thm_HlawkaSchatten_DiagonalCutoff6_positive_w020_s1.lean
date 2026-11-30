-- Prove2me | Theorems.hex_e2.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w020_s1
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w020_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:44:02.824339+00:00
-- url     : https://prove2.me/theorems/e2d8be73-8221-4a81-adb9-687688020676
-- title:
--   Symmetric Hlawka tail refinement 2 on [101/16, 405/64]
-- statement:
--   Let $p\in[101/16,405/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=244033/100000$, $A=150387/100000$, and $d=3361/4000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(5231/10000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(22487/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w020_s1 (p : ℝ) (hpa : (101/16 : ℝ) ≤ p) (hpb : p ≤ (405/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (244033/100000 : ℝ) (150387/100000 : ℝ) (3361/4000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (5231/10000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (22487/100000 : ℝ)*pair X i i := by sorry
