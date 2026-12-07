-- Prove2me | Theorems.hex_f0.hex_e0.Thm_PositivityTheory_LocInh_loc2_map_comp
-- name    : PositivityTheory.LocInh.loc2_map_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:54.114136+00:00
-- url     : https://prove2.me/theorems/f0e0cd80-0efc-506d-a0d6-2f552e57032e
-- title:
--   Loc Inh: loc2 map comp
-- statement:
--   The Loc Inh construction uses the loc2 map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L78-L81

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {A : Type} [CommRing A] {a t : A}

theorem PositivityTheory.LocInh.loc2_map_comp (f : A →+* A) (ha : f a = a) (c : A) (hc : IsUnit (Per6.Loc2.mk₀ a t c))
    (ht : f t = c * t) :
    (Per6.Loc2.map f ha c hc ht).comp (Per6.Loc2.mk₀ a t) = (Per6.Loc2.mk₀ a t).comp f := by sorry
