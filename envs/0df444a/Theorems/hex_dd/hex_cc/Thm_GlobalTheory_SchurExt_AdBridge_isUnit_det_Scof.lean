-- Prove2me | Theorems.hex_dd.hex_cc.Thm_GlobalTheory_SchurExt_AdBridge_isUnit_det_Scof
-- name    : GlobalTheory.SchurExt.AdBridge.isUnit_det_Scof
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:40.408017+00:00
-- url     : https://prove2.me/theorems/ddccc96e-a234-58a1-81fe-bb76a5f95189
-- title:
--   Ad Bridge: is Unit det Scof
-- statement:
--   The Ad Bridge construction uses the is Unit det Scof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean#L103-L106

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.AdBridge
variable {R : Type} [CommRing R] {m r : ℕ}

theorem GlobalTheory.SchurExt.AdBridge.isUnit_det_Scof (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) (hM : IsUnit M.det)
    (h : IsUnit (Dof M).det) : IsUnit (Scof M).det := by sorry
