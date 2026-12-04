-- Prove2me | Theorems.hex_fe.hex_04.Thm_P2M_GlobalTheory_OrdLoc_finiteIndex_of_open__371d2f11e601
-- name    : P2M_GlobalTheory_OrdLoc_finiteIndex_of_open__371d2f11e601
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:04.160086+00:00
-- url     : https://prove2.me/theorems/fe048bf6-30d4-57e4-9579-2e55a736a173
-- title:
--   P2 M Global Theory Ord Loc finite Index of open  371d2f11e601: P2 M Global Theory Ord Loc finite Index of open  371d2f11e601
-- statement:
--   The P2 M Global Theory Ord Loc finite Index of open  371d2f11e601 construction uses the P2 M Global Theory Ord Loc finite Index of open  371d2f11e601 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ChosenFrobeniusIsFrobenius.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ChosenFrobeniusIsFrobenius.lean#L22-L24

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_f6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobDense
import Definitions.hex_6c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]

theorem P2M_GlobalTheory_OrdLoc_finiteIndex_of_open__371d2f11e601 (H : OpenSubgroup (GQ l)) : (H : Subgroup (GQ l)).FiniteIndex := by sorry

alias «GlobalTheory».«OrdLoc».«finiteIndex_of_open'» := P2M_GlobalTheory_OrdLoc_finiteIndex_of_open__371d2f11e601
