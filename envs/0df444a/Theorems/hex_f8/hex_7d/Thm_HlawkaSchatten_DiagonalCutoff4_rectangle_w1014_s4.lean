-- Prove2me | Theorems.hex_f8.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1014_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1014_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:03:53.271542+00:00
-- url     : https://prove2.me/theorems/f87d45ff-bd63-4eb3-adf1-fa7afcd521d9
-- title:
--   Hlawka positive-tail refinement 5 near exponent four
-- statement:
--   Let $p\in[4103/1024,8207/2048]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=146982509/100000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(10221/100000)M_i$ and $(14981/100000)M_i$. Then every pair tail lies between $(10907/100000)M_i$ and $(14253/100000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1014_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4103/1024 : ℝ) ≤ p) (hpb : p ≤ (8207/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (146982509/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14981/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10221/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10907/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14253/100000 : ℝ)*pair X i i := by sorry
