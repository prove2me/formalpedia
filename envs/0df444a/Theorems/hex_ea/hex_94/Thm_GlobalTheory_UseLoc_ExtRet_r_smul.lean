-- Prove2me | Theorems.hex_ea.hex_94.Thm_GlobalTheory_UseLoc_ExtRet_r_smul
-- name    : GlobalTheory.UseLoc.ExtRet.r_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:14.268524+00:00
-- url     : https://prove2.me/theorems/ea945cd0-9bcc-5e1c-8b95-b72752f71011
-- title:
--   Ext Ret: r smul
-- statement:
--   The Ext Ret construction uses the r smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L24-L31

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldExtensionOfIntegralRetraction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Formalism.BasicNotions.Loc GlobalTheory.UseLoc
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.ExtRet
variable {l : ℕ} [Fact l.Prime] {LL LL' : FinExt l}

theorem GlobalTheory.UseLoc.ExtRet.r_smul (h : LL.1 ≤ LL'.1) (r : ↥(OL LL') →+ ↥(OL LL))
    (hr : ∀ (a : ↥(OL LL)) (x : ↥(OL LL')), r (incO h a * x) = a * r x) (c : ℤ_[l]) (z : ↥(OL LL')) :
    ((r (c • z) : ↥(OL LL)) : LL.1) = algebraMap ℤ_[l] LL.1 c * ((r z : ↥(OL LL)) : LL.1) := by sorry
