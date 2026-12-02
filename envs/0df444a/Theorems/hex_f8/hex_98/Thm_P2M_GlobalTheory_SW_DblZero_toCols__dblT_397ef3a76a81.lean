-- Prove2me | Theorems.hex_f8.hex_98.Thm_P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81
-- name    : P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:19:05.326421+00:00
-- url     : https://prove2.me/theorems/f8981073-d8c6-5816-95ad-78418dc28ee7
-- title:
--   P2 M Global Theory SW Dbl Zero to Cols  dbl T 397ef3a76a81: P2 M Global Theory SW Dbl Zero to Cols  dbl T 397ef3a76a81
-- statement:
--   The P2 M Global Theory SW Dbl Zero to Cols  dbl T 397ef3a76a81 construction uses the P2 M Global Theory SW Dbl Zero to Cols  dbl T 397ef3a76a81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledHermitianTestFunctionZeroAndNorm.lean#L231-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledHermitianTestFunctionZeroAndNorm.lean#L231-L234

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinsumQuotientOfLe
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_a6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TestFunctionWitness
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLawsStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)

theorem P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81 (y₁ y₂ : Matrix (Fin n) (Fin r) E) :
    (Matrix.fromCols y₁ y₂ * dblT X).toCols₁ = y₁ - y₂ := by sorry

alias «GlobalTheory».«SW».«DblZero».«toCols₁_dblT» := P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81
