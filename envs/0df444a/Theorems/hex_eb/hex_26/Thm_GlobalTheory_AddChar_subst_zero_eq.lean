-- Prove2me | Theorems.hex_eb.hex_26.Thm_GlobalTheory_AddChar_subst_zero_eq
-- name    : GlobalTheory.AddChar.subst_zero_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:10:24.993544+00:00
-- url     : https://prove2.me/theorems/eb2633ac-56cb-57f3-a5ce-ae52b54afd81
-- title:
--   Add Char: subst zero eq
-- statement:
--   The Add Char construction uses the subst zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EqMvExpOfAdditive.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EqMvExpOfAdditive.lean#L14-L27

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_00.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieTop
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqMvExpOfAdditive
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open NumberField IsLocalRing Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory GlobalTheory.AddChar
open MvPowerSeries

theorem GlobalTheory.AddChar.subst_zero_eq {C : Type} [Field C] {κ τ : Type} [Fintype κ] (F : MvPowerSeries κ C) :
    MvPowerSeries.subst (fun _ : κ => (0 : MvPowerSeries τ C)) F = MvPowerSeries.C (constantCoeff F) := by sorry
