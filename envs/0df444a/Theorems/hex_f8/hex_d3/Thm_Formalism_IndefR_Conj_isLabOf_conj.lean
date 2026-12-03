-- Prove2me | Theorems.hex_f8.hex_d3.Thm_Formalism_IndefR_Conj_isLabOf_conj
-- name    : Formalism.IndefR.Conj.isLabOf_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:09:09.159712+00:00
-- url     : https://prove2.me/theorems/f8d33ba1-26d6-51f5-8ee4-27295fbd2f62
-- title:
--   Conj: is Lab Of conj
-- statement:
--   The Conj construction uses the is Lab Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsThPKernelSigBase.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsThPKernelSigBase.lean#L57-L60

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Conj.isLabOf_conj {σ : D.what₂.LL →+* ℂ} {A : ArchLab D} (h : IsLabOf σ A) :
    IsLabOf ((starRingEnd ℂ).comp σ) A.flip := by sorry
