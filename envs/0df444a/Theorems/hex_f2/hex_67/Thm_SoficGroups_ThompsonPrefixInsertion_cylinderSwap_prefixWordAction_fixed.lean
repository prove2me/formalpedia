-- Prove2me | Theorems.hex_f2.hex_67.Thm_SoficGroups_ThompsonPrefixInsertion_cylinderSwap_prefixWordAction_fixed
-- name    : SoficGroups.ThompsonPrefixInsertion.cylinderSwap_prefixWordAction_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:21.748479+00:00
-- url     : https://prove2.me/theorems/f26732f6-b6cd-42ec-a869-5d5efc2d2c3f
-- title:
--   SoficGroups.ThompsonPrefixInsertion.cylinderSwap_prefixWordAction_fixed
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff
universe u₁ u₂ u₃
open SoficGroups.ThompsonPrefixInsertion
open scoped commutatorElement

theorem SoficGroups.ThompsonPrefixInsertion.cylinderSwap_prefixWordAction_fixed
    (a b w : List (Fin 2))
    (hab : ¬ a <+: b) (hba : ¬ b <+: a)
    (haw : ¬ a <+: w) (hwa : ¬ w <+: a)
    (hbw : ¬ b <+: w) (hwb : ¬ w <+: b) :
    PrefixWordAction (cylinderSwap a b hab hba) w w := by sorry
