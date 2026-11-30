-- Prove2me | Theorems.hex_eb.hex_76.Thm_SplitProperties_secondPart_range_interval_coe
-- name    : SplitProperties.secondPart_range_interval_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:50.209132+00:00
-- url     : https://prove2.me/theorems/eb76ab6e-467a-548c-92ad-72f1c04b6fc5
-- title:
--   Split Properties: second Part range interval coe
-- statement:
--   When γ is a dipath, an we split it on the intervals [0, 1/(n+1)] and [1/(n+1), 1], then the image of γ of
--     [(i+1)/(n+1), (i+2)/(n+1)] is equal to the image the second part of γ of [i/n, (i+1)/n].
--     Version with interval of real numbers
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L224-L236
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L224-L236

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

theorem SplitProperties.secondPart_range_interval_coe (γ : Dipath x₀ x₁) {i n : ℕ} (hi : i < n) (hn : 0 < n):
    (SecondPart γ (Fraction.ofPos (Nat.succ_pos n))).extend '' Icc (↑i/↑n) ((↑i+1)/↑n) =
    γ.extend ''  Icc ((↑i+1)/(↑n+1)) ((↑i+1+1)/(↑n+1)) := by sorry
