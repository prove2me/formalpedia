-- Prove2me | Theorems.hex_f7.hex_59.Thm_GlobalTheory_ArcQ_IsoTime_trace_mul_pairE
-- name    : GlobalTheory.ArcQ.IsoTime.trace_mul_pairE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:04.206051+00:00
-- url     : https://prove2.me/theorems/f75916a4-d5ba-55d8-b51c-86cb1ad67a66
-- title:
--   Iso Time: trace mul pair E
-- statement:
--   The Iso Time construction uses the trace mul pair E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfSumSq.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfSumSq.lean#L17-L48

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfSumSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.IsoTime
variable {E : Type} [Field E] [NumberField E] {X : Type} [AddCommGroup X] [Module (𝓞 E) X]

theorem GlobalTheory.ArcQ.IsoTime.trace_mul_pairE (ξ : Module.Dual ℤ X) (b : 𝓞 E) (x : X) :
    Algebra.trace ℚ E ((b : E) * pairE ξ x) = (ξ (b • x) : ℚ) := by sorry
