-- Prove2me | Theorems.hex_f0.hex_4a.Thm_SplitProperties_firstPart_range_interval_partial
-- name    : SplitProperties.firstPart_range_interval_partial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:24.403084+00:00
-- url     : https://prove2.me/theorems/f04a94a7-7962-5c0c-a2dd-b55d4d11bb25
-- title:
--   Split Properties: first Part range interval partial
-- statement:
--   If `γ` is a path, then the image of `[i/(d+1), (i+1)/(d+1)]` under `γ` split at `(d+1)/(n+1)` is the
--   image of `[i/(n+1), (i+1)/(n+1)]` under `γ`
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L108-L124
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L108-L124

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties

theorem SplitProperties.firstPart_range_interval_partial (γ : Dipath x₀ x₁) {n d i : ℕ} (hd : d.succ < n.succ) (hi : i < d.succ) :
  (FirstPart γ (Fraction (Nat.succ_pos n) (le_of_lt hd))) '' Icc -- First part at (d + 1)/(n + 1)
    (Fraction (Nat.succ_pos d) (le_of_lt hi)) -- frac i/(d+1)
    (Fraction (Nat.succ_pos d) (Nat.succ_le_of_lt hi)) -- frac (i+1)/(d+1)
    = γ ''  Icc
    (Fraction (Nat.succ_pos n) (le_of_lt (lt_trans hi hd))) -- frac i/(n+1)
    (Fraction (Nat.succ_pos n) (Nat.succ_le_of_lt (lt_trans hi hd))) -- frac (i+1)/(n+1)
  := by sorry
