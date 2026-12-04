-- Prove2me | Theorems.hex_fb.hex_01.Thm_GlobalTheory_MemLoc_exists_unit_frobenius_eq_mul
-- name    : GlobalTheory.MemLoc.exists_unit_frobenius_eq_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:14:12.825972+00:00
-- url     : https://prove2.me/theorems/fb01d103-7551-5a3d-b3bd-3c63e2f1f6ce
-- title:
--   Mem Loc: exists unit frobenius eq mul
-- statement:
--   The Mem Loc construction uses the exists unit frobenius eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedPeriodAinfUnit.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedPeriodAinfUnit.lean#L34-L44

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltFieldStatement
import Definitions.hex_93.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltGaloisActionRootOfUnityCoprimeStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ea.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.exists_unit_frobenius_eq_mul (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] [IsAlgClosed k]
    (u : WittVector l k) (hu : IsUnit u) :
    ∃ w : WittVector l k, IsUnit w ∧ WittVector.frobenius w = u * w := by sorry
