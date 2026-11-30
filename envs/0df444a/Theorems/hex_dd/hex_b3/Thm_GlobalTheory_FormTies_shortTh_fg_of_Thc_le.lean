-- Prove2me | Theorems.hex_dd.hex_b3.Thm_GlobalTheory_FormTies_shortTh_fg_of_Thc_le
-- name    : GlobalTheory.FormTies.shortTh_fg_of_Thc_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:31:26.827796+00:00
-- url     : https://prove2.me/theorems/ddb3103e-3715-5f76-ba07-978071f439e8
-- title:
--   Form Ties: short Th fg of Thc le
-- statement:
--   The Form Ties construction uses the short Th fg of Thc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/EmbShortThLeThetaPlain.lean#L138-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/EmbShortThLeThetaPlain.lean#L138-L151

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
variable {D : D7}
variable {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem GlobalTheory.FormTies.shortTh_fg_of_Thc_le (X : WeightAlgebra.PJ D B P6 j) (w : WeightFamilies.Wt D j) {s : 𝓞 B.KO} (hs : s ≠ 0)
    (hle : X.Thc s w ≤ B.Mlat j w) (hM : (B.Mlat j w).FG) : (X.shortTh w).FG := by sorry
