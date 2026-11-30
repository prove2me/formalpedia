-- Prove2me | Theorems.hex_f4.hex_1a.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w063_s1
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w063_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:58:56.686127+00:00
-- url     : https://prove2.me/theorems/f41a578d-02f3-4ecf-b09b-a197cc4e35bb
-- title:
--   Symmetric Hlawka tail refinement 2 on [63/8, 127/16]
-- statement:
--   Let $p\in[63/8,127/16]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=312957/100000$, $A=142413/100000$, and $d=86977/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(41303/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(1877/10000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w063_s1 (p : ℝ) (hpa : (63/8 : ℝ) ≤ p) (hpb : p ≤ (127/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (312957/100000 : ℝ) (142413/100000 : ℝ) (86977/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (41303/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (1877/10000 : ℝ)*pair X i i := by sorry
