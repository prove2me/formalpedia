-- Prove2me | Theorems.hex_f9.hex_46.Thm_P2M_Formalism_L2_KerInert_K1_expS_add__eb5cad2061fa
-- name    : P2M_Formalism_L2_KerInert_K1_expS_add__eb5cad2061fa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:42:23.194478+00:00
-- url     : https://prove2.me/theorems/f94641da-9754-51e7-a9ae-57a2d13ef0d5
-- title:
--   P2 M Formalism L2 Ker Inert K1 exp S add  eb5cad2061fa: P2 M Formalism L2 Ker Inert K1 exp S add  eb5cad2061fa
-- statement:
--   The P2 M Formalism L2 Ker Inert K1 exp S add  eb5cad2061fa construction uses the P2 M Formalism L2 Ker Inert K1 exp S add  eb5cad2061fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L50-L53

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_KerInert_K1_expS_add__eb5cad2061fa {σ : Type} (f g : MvPowerSeries σ (K0 p)) (hf : MvPowerSeries.constantCoeff f = 0)
    (hg : MvPowerSeries.constantCoeff g = 0) : expS p (f + g) = expS p f * expS p g := by sorry

alias «Formalism».«L2».«KerInert».«K1».«expS_add'» := P2M_Formalism_L2_KerInert_K1_expS_add__eb5cad2061fa
