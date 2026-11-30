-- Prove2me | Theorems.hex_de.hex_e6.Thm_SplitProperties_trans_image_inv_eq_first
-- name    : SplitProperties.trans_image_inv_eq_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:28:11.345361+00:00
-- url     : https://prove2.me/theorems/dee67215-63f5-5237-8775-ac1da7814670
-- title:
--   Split Properties: trans image inv eq first
-- statement:
--   If `γ₁` and `γ₂` are two paths, then `γ₁.trans γ₂` evaluated at `1/(2n+2)` is the same as
--   `γ₁` evaluated at `1/(n+1)`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L661-L668
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L661-L668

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
variable {x₂ : X}
open AuxEqualities

theorem SplitProperties.trans_image_inv_eq_first (γ₁: Dipath x₀ x₁) (γ₂ : Dipath x₁ x₂) (n : ℕ) :
    (γ₁.trans γ₂) (Fraction.ofPos (Nat.succ_pos (n + n).succ)) =
      γ₁ (Fraction.ofPos (Nat.succ_pos n)) := by sorry
