-- Prove2me | Theorems.hex_dc.hex_9f.Thm_P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_add___3af28fcb7c53
-- name    : P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_add___3af28fcb7c53
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:07:15.699364+00:00
-- url     : https://prove2.me/theorems/dc9fa566-5dec-5c1b-886d-8ba7ccc23c41
-- title:
--   P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv add   3af28fcb7c53: P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv add   3af28fcb7c53
-- statement:
--   The P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv add   3af28fcb7c53 construction uses the P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv add   3af28fcb7c53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntUnit.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntUnit.lean#L34-L37

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_a3.hex_c3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntUnit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntegralUnitSubstitution
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_add___3af28fcb7c53 {σ : Type} {f g : MvPowerSeries σ ℂ_[p]} (hf : MvPowerSeries.constantCoeff f = 0)
    (hg : MvPowerSeries.constantCoeff g = 0) :
    Formalism.MainNotions.TaylorLogMetric.expMv (f + g) = Formalism.MainNotions.TaylorLogMetric.expMv f * Formalism.MainNotions.TaylorLogMetric.expMv g := by sorry

alias «Formalism».«L2».«KerInert».«IntegralUnitSubstitution».«expMv_add''» := P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_add___3af28fcb7c53
