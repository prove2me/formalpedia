-- Prove2me | Theorems.hex_f1.hex_bf.Thm_GlobalTheory_BadPlaceExp_under_eq_of_isConjPl
-- name    : GlobalTheory.BadPlaceExp.under_eq_of_isConjPl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:51:11.857732+00:00
-- url     : https://prove2.me/theorems/f1bf9675-7b9b-5fdf-8d64-f10ecf9e1300
-- title:
--   Bad Place Exp: under eq of is Conj Pl
-- statement:
--   The Bad Place Exp construction uses the under eq of is Conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistAndNuRamifiedPlaceDegreeOneExponentTwo.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistAndNuRamifiedPlaceDegreeOneExponentTwo.lean#L8-L20

import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAndNuRamifiedPlaceDegreeOneExponentTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.BadPlaceExp

theorem GlobalTheory.BadPlaceExp.under_eq_of_isConjPl {D : D7} {w w' : HeightOneSpectrum (𝓞 D.host.E)} (h : Formalism.IndefR.Lev.IsConjPl w w') :
    w.under (𝓞 D.host.F) = w'.under (𝓞 D.host.F) := by sorry
