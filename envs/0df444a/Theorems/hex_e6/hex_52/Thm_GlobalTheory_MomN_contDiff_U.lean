-- Prove2me | Theorems.hex_e6.hex_52.Thm_GlobalTheory_MomN_contDiff_U
-- name    : GlobalTheory.MomN.contDiff_U
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:40:40.604097+00:00
-- url     : https://prove2.me/theorems/e652c389-2e50-54dc-abce-6bab5be2a061
-- title:
--   Mom N: cont Diff U
-- statement:
--   The Mom N construction uses the cont Diff U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalizedVectorTranslatesPrimeOrderIntegral.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalizedVectorTranslatesPrimeOrderIntegral.lean#L20-L30

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_70.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsProdAndSumStatement
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseThetaTensorPowerTranslatesIntegralStatement
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateNormalizedVectorIntegralCombTensorPowerStatement
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeakApproximationUnitaryLatticesSplitPrimeStatement
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryPairPullbackLatticesTranslatesStatement
import Definitions.hex_9e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedVectorTranslatesPrimeOrderIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomN

theorem GlobalTheory.MomN.contDiff_U {D : D7} {N N' : ℕ} (T : Tor D) (t : VC D N N') {G : VC D N N' → ℂ} (hG : ContDiff ℂ ⊤ G) :
    ContDiff ℂ ⊤ (U D T t G) := by sorry
