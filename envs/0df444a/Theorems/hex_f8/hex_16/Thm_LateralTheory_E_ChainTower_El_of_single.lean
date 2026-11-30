-- Prove2me | Theorems.hex_f8.hex_16.Thm_LateralTheory_E_ChainTower_El_of_single
-- name    : LateralTheory.E.ChainTower.El_of_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:36.262289+00:00
-- url     : https://prove2.me/theorems/f816d8e8-6cc2-52ff-a0dd-cf36d4beac07
-- title:
--   Chain Tower: El of single
-- statement:
--   The Chain Tower construction uses the El of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L147-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L147-L173

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem LateralTheory.E.ChainTower.El_of_single [HasZeroObject C] {X Y : C} (g : X ⟶ Y) (M : CochainComplex C ℤ) (k m n : ℤ) (hk : k + 1 = m)
    (hm : m + 1 = n) (h : Rl ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map g) M k m n) : El g M k m n := by sorry
