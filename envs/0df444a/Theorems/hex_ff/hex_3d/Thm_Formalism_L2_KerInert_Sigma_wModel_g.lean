-- Prove2me | Theorems.hex_ff.hex_3d.Thm_Formalism_L2_KerInert_Sigma_wModel_g
-- name    : Formalism.L2.KerInert.Sigma.wModel_g
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:25.696155+00:00
-- url     : https://prove2.me/theorems/ff3d1692-b369-5328-b220-f136a89da505
-- title:
--   Sigma: w Model g
-- statement:
--   The Sigma construction uses the w Model g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PadicNormTwoHundredSixteenEqOneOfFiveLe.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PadicNormTwoHundredSixteenEqOneOfFiveLe.lean#L55-L66

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_7b.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjTheta0
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_51.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_HomotheticLatticeIntegralOf
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_87.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PadicNormTwoHundredSixteenEqOneOfFiveLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Sigma
open NumberField Formalism.BasicNotions

theorem Formalism.L2.KerInert.Sigma.wModel_g {p : ℕ} [Fact p.Prime] (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
    (a2 a3 : Formalism.MainNotions.TaylorLogMetric.Qbar) (h2 : Formalism.MainNotions.TaylorLogMetric.g2 Λ = a2) (h3 : Formalism.MainNotions.TaylorLogMetric.g3 Λ = a3) :
    Formalism.L2.Th1.A.g₂ (Formalism.MainNotions.TaylorLogMetric.wModel lam Λ) = lam a2 ∧ Formalism.L2.Th1.A.g₃ (Formalism.MainNotions.TaylorLogMetric.wModel lam Λ) = lam a3 := by sorry
