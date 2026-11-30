-- Prove2me | Theorems.hex_eb.hex_56.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w044_s2
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w044_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:52:45.67121+00:00
-- url     : https://prove2.me/theorems/eb5619ee-bc8b-48b6-8c1b-054b808327a3
-- title:
--   Symmetric Hlawka tail refinement 3 on [111/16, 223/32]
-- statement:
--   Let $p\in[111/16,223/32]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=135709/50000$, $A=146637/100000$, and $d=85353/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(4921/25000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(717/4000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w044_s2 (p : ℝ) (hpa : (111/16 : ℝ) ≤ p) (hpb : p ≤ (223/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (135709/50000 : ℝ) (146637/100000 : ℝ) (85353/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4921/25000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (717/4000 : ℝ)*pair X i i := by sorry
