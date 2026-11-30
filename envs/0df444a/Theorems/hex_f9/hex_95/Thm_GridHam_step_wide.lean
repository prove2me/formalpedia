-- Prove2me | Theorems.hex_f9.hex_95.Thm_GridHam_step_wide
-- name    : GridHam.step_wide
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T22:16:04.234551+00:00
-- url     : https://prove2.me/theorems/f995d164-42cf-4f79-86e9-43cde11aaef3
-- title:
--   Grid Ham: step wide
-- statement:
--   **Induction step, `h ≤ w`, any order of endpoints.**
--
--   Source: https://github.com/zzyzek/GridHam2D-Lean/blob/45eec4d0c85c2d5b6d44a6bf032b2092536cecac/GridHam/Main.lean#L119-L128
-- source:
--   https://github.com/zzyzek/GridHam2D-Lean/blob/45eec4d0c85c2d5b6d44a6bf032b2092536cecac/GridHam/Main.lean#L119-L128

module
public import Definitions.hex_93.hex_cd.Def_GridHam_PrimeTable
public import Definitions.hex_39.hex_16.Def_GridHam_Arith
public import Definitions.hex_2e.hex_53.Def_GridHam_StripSplit
public import Definitions.hex_ef.hex_38.Def_GridHam_Reduction
public import Definitions.hex_82.hex_b1.Def_GridHam_Necessity
public import Definitions.hex_bf.hex_6a.Def_GridHam_Main
set_option autoImplicit true
@[expose] public section
public section
open GridHam

theorem GridHam.step_wide (n : ℕ) (IH : SuffP n) (w h : ℕ) (s t : Coord)
    (hsz : w + h ≤ n + 1) (hwh : h ≤ w)
    (hs : InBounds w h s) (ht : InBounds w h t) (hst : s ≠ t)
    (hacc : IsAcceptable w h s t) : HasHamPath w h s t := by sorry
