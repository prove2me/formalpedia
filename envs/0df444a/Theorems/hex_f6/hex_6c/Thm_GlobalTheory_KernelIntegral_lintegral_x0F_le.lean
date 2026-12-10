-- Prove2me | Theorems.hex_f6.hex_6c.Thm_GlobalTheory_KernelIntegral_lintegral_x0F_le
-- name    : GlobalTheory.KernelIntegral.lintegral_x0F_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:22:43.442453+00:00
-- url     : https://prove2.me/theorems/f66ce401-002a-5ec7-a40d-c4ceb08e8b76
-- title:
--   Kernel Integral: lintegral x0 F le
-- statement:
--   The Kernel Integral construction uses the lintegral x0 F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUnitaryKernelLeExpPowEight.lean#L159-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUnitaryKernelLeExpPowEight.lean#L159-L215

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralFlagDensityFibreBoundedDomain
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorFlagDensityGlueLowerUnitriangular
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecomposition
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralPiFibreMeasurePreserving
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinates
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUnitaryKernelLeExpPowEight
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open Matrix Formalism.DegreeFormula Formalism.MJ GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.KernelIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.KernelIntegral.lintegral_x0F_le (X : Data E r) {j : ℕ} (hj : j ≤ r) (hp : X.p0 = r - j) {bb : ℝ} (hbb : (r : ℝ) ≤ bb) :
    ∫⁻ z, ENNReal.ofReal (kaF X (x0F X) bb z) ∂muF X (x0F X) ≤
      (ENNReal.ofReal (1 / (flagConst j * flagConst (r - j))) * volume (cube j (r - j))) ^ X.Ψ.card := by sorry
