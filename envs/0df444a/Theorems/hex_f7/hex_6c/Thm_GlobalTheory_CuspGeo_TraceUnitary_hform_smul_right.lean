-- Prove2me | Theorems.hex_f7.hex_6c.Thm_GlobalTheory_CuspGeo_TraceUnitary_hform_smul_right
-- name    : GlobalTheory.CuspGeo.TraceUnitary.hform_smul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:45.623679+00:00
-- url     : https://prove2.me/theorems/f76c9aff-b227-5a42-8b6c-09fd3579ce45
-- title:
--   Trace Unitary: hform smul right
-- statement:
--   The Trace Unitary construction uses the hform smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L32-L35

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_0e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TraceUnitary
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]

theorem GlobalTheory.CuspGeo.TraceUnitary.hform_smul_right (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) (a : E) :
    Formalism.UG.hform σ J x (a • y) = a * Formalism.UG.hform σ J x y := by sorry
