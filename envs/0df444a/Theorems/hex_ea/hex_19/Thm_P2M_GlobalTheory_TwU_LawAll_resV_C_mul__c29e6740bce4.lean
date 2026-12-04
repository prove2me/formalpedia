-- Prove2me | Theorems.hex_ea.hex_19.Thm_P2M_GlobalTheory_TwU_LawAll_resV_C_mul__c29e6740bce4
-- name    : P2M_GlobalTheory_TwU_LawAll_resV_C_mul__c29e6740bce4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:18.591691+00:00
-- url     : https://prove2.me/theorems/ea19c5b6-6ec0-5132-a984-a06ed0511c21
-- title:
--   P2 M Global Theory Tw U Law All res V C mul  c29e6740bce4: P2 M Global Theory Tw U Law All res V C mul  c29e6740bce4
-- statement:
--   The P2 M Global Theory Tw U Law All res V C mul  c29e6740bce4 construction uses the P2 M Global Theory Tw U Law All res V C mul  c29e6740bce4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L52-L55

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {σ R : Type} [Fintype σ] [CommRing R]

theorem P2M_GlobalTheory_TwU_LawAll_resV_C_mul__c29e6740bce4 {ι κ : Type} (f : κ → ι) (a : R) (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.C a * g) = MvPowerSeries.C a * resV f g := by sorry

alias «GlobalTheory».«TwU».«LawAll».«resV_C_mul'» := P2M_GlobalTheory_TwU_LawAll_resV_C_mul__c29e6740bce4
