-- Prove2me | Theorems.hex_e0.hex_8b.Thm_P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc
-- name    : P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:39.167552+00:00
-- url     : https://prove2.me/theorems/e08bda24-51fb-55a4-bab3-a6e086e90b19
-- title:
--   P2 M Split Properties Aux Equalities e  df5b1ff79cbc: P2 M Split Properties Aux Equalities e  df5b1ff79cbc
-- statement:
--   The P2 M Split Properties Aux Equalities e  df5b1ff79cbc construction uses the P2 M Split Properties Aux Equalities e  df5b1ff79cbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L517-L529
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L517-L529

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
open SplitProperties.AuxEqualities

theorem P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc (n : ℕ) (r : ℝ) :
    2 * (r / (n + n + 1 + 1 + 1 + 1 : ℝ) + ((n : ℝ) + 1 + (↑n + 1) + 1 + 1)⁻¹) =
    (r + 1) / (↑n + 1 + 1) := by sorry

alias «SplitProperties».«AuxEqualities».«e₅» := P2M_SplitProperties_AuxEqualities_e__df5b1ff79cbc
