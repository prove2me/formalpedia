-- Prove2me | Theorems.hex_f4.hex_fb.Thm_GlobalTheory_OneMapRef_VacUnit_lintegral_sub
-- name    : GlobalTheory.OneMapRef.VacUnit.lintegral_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:47:16.62368+00:00
-- url     : https://prove2.me/theorems/f4fbf905-a94e-55d1-87bb-143ef642ce7b
-- title:
--   Vac Unit: lintegral sub
-- statement:
--   The Vac Unit construction uses the lintegral sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSqGaussProd.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSqGaussProd.lean#L33-L60

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_30.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpace
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaInnerProductEqRealTorusMean
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLine
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NsmulMemHatA
import Definitions.hex_d4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSqGaussProd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.VacUnit
open MeasureTheory Measure
open scoped ENNReal Pointwise

theorem GlobalTheory.OneMapRef.VacUnit.lintegral_sub {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd₂ V] {μ : Measure V}
    [μ.IsAddLeftInvariant] {Γ B : AddSubgroup V} [Countable B] (h : Γ ≤ B) {Fd F : Set V}
    (hFd : IsAddFundamentalDomain Γ Fd μ) (hF : IsAddFundamentalDomain B F μ) (Φ : V → ℝ≥0∞)
    (hΦ : ∀ b ∈ B, ∀ v, Φ (b + v) = Φ v) :
    ∫⁻ v in Fd, Φ v ∂μ = ∑' _ : B ⧸ Γ.addSubgroupOf B, ∫⁻ v in F, Φ v ∂μ := by sorry
