-- Prove2me | Theorems.hex_f9.hex_4d.Thm_GlobalTheory_ArcSeries_exists_series
-- name    : GlobalTheory.ArcSeries.exists_series
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:25:22.564718+00:00
-- url     : https://prove2.me/theorems/f94d61c1-8294-52ec-a52d-b548f4d5a2c8
-- title:
--   Arc Series: exists series
-- statement:
--   The Arc Series construction uses the exists series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcSeriesIntegralAlgebraicOverPowerSeries.lean#L93-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcSeriesIntegralAlgebraicOverPowerSeries.lean#L93-L231

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_11.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSums
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_18.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValuesStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositiveStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegraStatement
import Definitions.hex_eb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcIsometryTorsionIntegralGaugeStatement
import Definitions.hex_1f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnitsStatement
import Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDimensionalFieldDegenerationValuesStatement
import Definitions.hex_6a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionClassesDescendFiniteAlgebraStatement
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVRStatement
import Definitions.hex_cf.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuedFieldValuationCentreLePowStatement
import Definitions.hex_1c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxCosetNormGeStatement
import Definitions.hex_2d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedFieldStatement
import Definitions.hex_b3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelledTorsionValuesAdditiveKernelSurjectiveStatement
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ArcSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)

theorem GlobalTheory.ArcSeries.exists_series : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → Nonempty (Ser a K (algebraMap _ K)) := by sorry
