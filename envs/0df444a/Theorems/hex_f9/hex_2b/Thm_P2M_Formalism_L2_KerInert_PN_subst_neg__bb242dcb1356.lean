-- Prove2me | Theorems.hex_f9.hex_2b.Thm_P2M_Formalism_L2_KerInert_PN_subst_neg__bb242dcb1356
-- name    : P2M_Formalism_L2_KerInert_PN_subst_neg__bb242dcb1356
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:45:44.403977+00:00
-- url     : https://prove2.me/theorems/f92bfc4d-6875-537d-bc06-bdee43d087a8
-- title:
--   P2 M Formalism L2 Ker Inert PN subst neg  bb242dcb1356: P2 M Formalism L2 Ker Inert PN subst neg  bb242dcb1356
-- statement:
--   The P2 M Formalism L2 Ker Inert PN subst neg  bb242dcb1356 construction uses the P2 M Formalism L2 Ker Inert PN subst neg  bb242dcb1356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PhNorm.lean#L106-L108

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_7d.hex_54.Thm_P2M_Formalism_L2_Th1_A_subst_neg__662fad9e4892
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)

theorem P2M_Formalism_L2_KerInert_PN_subst_neg__bb242dcb1356 {f a : K⟦X⟧} (ha : constantCoeff a = 0) : (-f).subst a = -(f.subst a) := by sorry

alias «Formalism».«L2».«KerInert».«PN».«subst_neg'» := P2M_Formalism_L2_KerInert_PN_subst_neg__bb242dcb1356
