-- Prove2me | Theorems.hex_db.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c319063_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c319063_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:34:02.653135+00:00
-- url     : https://prove2.me/theorems/db892d17-6862-41b5-bd11-e833b83b7dac
-- title:
--   Hlawka collision chart 319064, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[79/16,5]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c319063_s1 (p : ℝ) (hpa : (79/16 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((37041/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(37041/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(73801/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(73801/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(71469/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(71469/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((51641/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51641/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(26079/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(26079/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(12477/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(12477/25000 : ℝ)*X 1 2) := by sorry
