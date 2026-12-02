-- Prove2me | Theorems.hex_ed.hex_90.Thm_P2M_GlobalTheory_ThetaHol_Hf_self__7872a553e6eb
-- name    : P2M_GlobalTheory_ThetaHol_Hf_self__7872a553e6eb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:06:34.810958+00:00
-- url     : https://prove2.me/theorems/ed90466e-57e7-5e5a-b714-85a0b60c87b7
-- title:
--   P2 M Global Theory Theta Hol Hf self  7872a553e6eb: P2 M Global Theory Theta Hol Hf self  7872a553e6eb
-- statement:
--   The P2 M Global Theory Theta Hol Hf self  7872a553e6eb construction uses the P2 M Global Theory Theta Hol Hf self  7872a553e6eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L99-L102

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {E : Type} [Field E] [NumberField E] (T : PT E) {ι : Type} [Fintype ι]
  (e : ι ≃ Idx T.dim)

theorem P2M_GlobalTheory_ThetaHol_Hf_self__7872a553e6eb (v : EuclideanSpace ℂ ι) : Hf v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by sorry

alias «GlobalTheory».«ThetaHol».«Hf_self'» := P2M_GlobalTheory_ThetaHol_Hf_self__7872a553e6eb
