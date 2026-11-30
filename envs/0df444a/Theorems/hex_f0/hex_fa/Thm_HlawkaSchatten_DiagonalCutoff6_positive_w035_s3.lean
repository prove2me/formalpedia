-- Prove2me | Theorems.hex_f0.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w035_s3
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w035_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:49:53.229511+00:00
-- url     : https://prove2.me/theorems/f0fa9c58-d05c-4e5c-b81d-6af9fbc99350
-- title:
--   Symmetric Hlawka tail refinement 4 on [213/32, 107/16]
-- statement:
--   Let $p\in[213/32,107/16]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=12953/5000$, $A=74103/50000$, and $d=5299/6250$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(18321/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(18307/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w035_s3 (p : ℝ) (hpa : (213/32 : ℝ) ≤ p) (hpb : p ≤ (107/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (12953/5000 : ℝ) (74103/50000 : ℝ) (5299/6250 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (18321/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (18307/100000 : ℝ)*pair X i i := by sorry
