-- Prove2me | Theorems.hex_e7.hex_95.Thm_GlobalTheory_UseLoc_ExtRet_algebraMap_ne_zero
-- name    : GlobalTheory.UseLoc.ExtRet.algebraMap_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:20:09.720208+00:00
-- url     : https://prove2.me/theorems/e795b396-f28c-59b5-8dfb-6c9de9cf4e75
-- title:
--   Ext Ret: algebra Map ne zero
-- statement:
--   The Ext Ret construction uses the algebra Map ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L11-L16

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldExtensionOfIntegralRetraction
import Theorems.hex_cc.hex_58.Thm_Formalism_DivisionValues_SemilocalBasisHermitianTwistDivisors_algebraMap_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.UseLoc.ExtRet.algebraMap_ne_zero (LL : FinExt l) {d : ℤ_[l]} (hd : d ≠ 0) : algebraMap ℤ_[l] LL.1 d ≠ 0 := by sorry
