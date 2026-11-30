-- Prove2me | Theorems.hex_e3.hex_65.Thm_P2M_GlobalTheory_EtaVal_IntSec_ofIntData___844597a8e2a4
-- name    : P2M_GlobalTheory_EtaVal_IntSec_ofIntData___844597a8e2a4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:39.977419+00:00
-- url     : https://prove2.me/theorems/e36577f2-5db9-4479-8183-0808c29e2295
-- title:
--   P2 M Global Theory Eta Val Int Sec of Int Data   844597a8e2a4: P2 M Global Theory Eta Val Int Sec of Int Data   844597a8e2a4
-- statement:
--   The P2 M Global Theory Eta Val Int Sec of Int Data   844597a8e2a4 construction uses the P2 M Global Theory Eta Val Int Sec of Int Data   844597a8e2a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TorusSections/ExistsSecTie.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TorusSections/ExistsSecTie.lean#L50-L52

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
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
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem P2M_GlobalTheory_EtaVal_IntSec_ofIntData___844597a8e2a4 {Xo : Moduli Dw l} {c : Coeff l} {T : CDVR} {io : c.F →+* T.Fr}
    {y : letI := io.toAlgebra; FrPt Xo c T.Fr} (I : IntData Xo c T io y) :
    letI := io.toAlgebra; (IntSec.ofIntData I).θ = I.θ := by sorry

alias «GlobalTheory».«EtaVal».«IntSec».«ofIntData_θ» := P2M_GlobalTheory_EtaVal_IntSec_ofIntData___844597a8e2a4
