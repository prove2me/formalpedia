-- Prove2me | Theorems.hex_df.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_cartanB_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.cartanB_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:52:11.113647+00:00
-- url     : https://prove2.me/theorems/dfa84ed4-2916-4a67-8309-923ead8eab7b
-- title:
--   Cartan Cosh Power: cartan B eq
-- statement:
--   The Cartan Cosh Power construction uses the cartan B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L55-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L55-L74

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.cartanB_eq {p q : ℕ} {g : UpqT p q} {B : Matrix (Fin p) (Fin q) ℂ} (h : IsCartan g B) :
    cartanB g = B := by sorry
