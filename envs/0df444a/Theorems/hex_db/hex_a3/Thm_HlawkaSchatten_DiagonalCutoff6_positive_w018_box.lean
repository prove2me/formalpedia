-- Prove2me | Theorems.hex_db.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w018_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w018_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:43:41.343838+00:00
-- url     : https://prove2.me/theorems/dba3e782-abe0-4e5b-be56-548c41af5a3d
-- title:
--   Diagonal Hlawka coordinate box on [201/32, 403/64]
-- statement:
--   Let $p\in[201/32,403/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=15167/6250$, $A=753/500$, and $d=5247/6250$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(17273/100000)M_i$ for $h\ne i$. Then
--   $$-8739/12500\le X_{ii}\le-59989/100000,\qquad 83587/100000\le X_{ji}\le 18747/20000\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w018_box (p : ℝ) (hpa : (201/32 : ℝ) ≤ p) (hpb : p ≤ (403/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15167/6250 : ℝ) (753/500 : ℝ) (5247/6250 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17273/100000 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(8739/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(59989/100000 : ℝ) else (83587/100000 : ℝ) ≤ X j i ∧ X j i ≤ (18747/20000 : ℝ) := by sorry
