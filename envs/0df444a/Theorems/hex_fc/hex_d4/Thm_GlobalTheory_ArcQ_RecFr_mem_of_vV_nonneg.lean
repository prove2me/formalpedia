-- Prove2me | Theorems.hex_fc.hex_d4.Thm_GlobalTheory_ArcQ_RecFr_mem_of_vV_nonneg
-- name    : GlobalTheory.ArcQ.RecFr.mem_of_vV_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:24:02.677305+00:00
-- url     : https://prove2.me/theorems/fcd49871-5c26-5c77-8ea0-89cca5e7ef51
-- title:
--   Rec Fr: mem of v V nonneg
-- statement:
--   The Rec Fr construction uses the mem of v V nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RecordAtOfIsArcFr.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RecordAtOfIsArcFr.lean#L25-L31

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChangeStatement
import Definitions.hex_77.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointIntegralOpenDiscStatement
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Definitions.hex_e0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFactorOfMemRange
import Definitions.hex_0f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecordAtOfIsArcFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.RecFr
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']

theorem GlobalTheory.ArcQ.RecFr.mem_of_vV_nonneg {x : K'} (h : 0 ≤ vV V x) : x ∈ Set.range (algebraMap V K') := by sorry
