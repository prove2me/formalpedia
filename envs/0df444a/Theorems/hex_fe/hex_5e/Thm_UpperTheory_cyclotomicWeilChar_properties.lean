-- Prove2me | Theorems.hex_fe.hex_5e.Thm_UpperTheory_cyclotomicWeilChar_properties
-- name    : UpperTheory.cyclotomicWeilChar_properties
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:47:38.223347+00:00
-- url     : https://prove2.me/theorems/fe5e4c41-4824-5692-9eee-58b5085fdcec
-- title:
--   Upper Theory: cyclotomic Weil Char properties
-- statement:
--   The Upper Theory construction uses the cyclotomic Weil Char properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CyclotomicWeilCharProperties.lean#L106-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CyclotomicWeilCharProperties.lean#L106-L125

import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_0a.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneRankOneLine
import Definitions.hex_d4.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneCharacterTwistPeriod
import Definitions.hex_b4.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CrystallinePeriodRingProperties
import Definitions.hex_f7.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CyclotomicWeilCharProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.Pst.DpstMap GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Wd

theorem UpperTheory.cyclotomicWeilChar_properties :
    UpperTheory.V.Af.Wd.CharWD := by sorry
