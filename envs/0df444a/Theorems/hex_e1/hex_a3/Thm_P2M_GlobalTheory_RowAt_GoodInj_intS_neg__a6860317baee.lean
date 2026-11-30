-- Prove2me | Theorems.hex_e1.hex_a3.Thm_P2M_GlobalTheory_RowAt_GoodInj_intS_neg__a6860317baee
-- name    : P2M_GlobalTheory_RowAt_GoodInj_intS_neg__a6860317baee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:36.024124+00:00
-- url     : https://prove2.me/theorems/e1a3e577-9944-5b7f-96f8-ce9064b5efce
-- title:
--   P2 M Global Theory Row At Good Inj int S neg  a6860317baee: P2 M Global Theory Row At Good Inj int S neg  a6860317baee
-- statement:
--   The P2 M Global Theory Row At Good Inj int S neg  a6860317baee construction uses the P2 M Global Theory Row At Good Inj int S neg  a6860317baee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RawChartTangentMaximalIdealOfNonDegenerate.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RawChartTangentMaximalIdealOfNonDegenerate.lean#L79-L80

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximalStatement
import Definitions.hex_00.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLogStatement
import Definitions.hex_34.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximalStatement
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowAt GlobalTheory.RowAt.GoodInj
open GlobalTheory.RowLaw.CvEnd GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}

theorem P2M_GlobalTheory_RowAt_GoodInj_intS_neg__a6860317baee {τ : Type} {F : MvPowerSeries τ C} (hF : IntS V F) : IntS V (-F) := by sorry

alias «GlobalTheory».«RowAt».«GoodInj».«intS_neg'» := P2M_GlobalTheory_RowAt_GoodInj_intS_neg__a6860317baee
