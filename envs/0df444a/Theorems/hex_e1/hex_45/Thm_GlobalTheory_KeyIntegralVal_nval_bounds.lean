-- Prove2me | Theorems.hex_e1.hex_45.Thm_GlobalTheory_KeyIntegralVal_nval_bounds
-- name    : GlobalTheory.KeyIntegralVal.nval_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:39:27.903923+00:00
-- url     : https://prove2.me/theorems/e145156b-ae64-55d9-8899-6dd8932e0fbf
-- title:
--   Key Integral Val: nval bounds
-- statement:
--   The Key Integral Val construction uses the nval bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeySectionValuationBoundsDifferent.lean#L55-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeySectionValuationBoundsDifferent.lean#L55-L101

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_e6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyScalarIsUnitOnIntegralModelsStatement
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniversalTripleFibreAtFramedPoint
import Definitions.hex_6a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisation
import Definitions.hex_cf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringComapEqNonunits
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyIntegralVal
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects

theorem GlobalTheory.KeyIntegralVal.nval_bounds {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {T : CDVR} {io : F →+* T.Fr}
    {e : ℕ} (ho : OverLa w T.V io e) {ι : Type} [Fintype ι] (x : ι → F) (z : ι → T.V) (n : ι → ℕ) (D : T.V)
    (u : T.Vˣ) (hx : ∀ i, x i ≠ 0) (hz : ∀ i, algebraMap T.V T.Fr (z i) = io (x i)) (hD : D ∣ ∏ i, z i ^ n i) :
    0 ≤ nval T.V e (algebraMap T.V T.Fr (D ^ 4 * (u : T.V))) ∧
      nval T.V e (algebraMap T.V T.Fr (D ^ 4 * (u : T.V))) ≤
        ((4 * ∑ i, (n i : ℝ) * (vLa (R := 𝓞 F) w (x i) : ℝ) : ℝ) : EReal) := by sorry
