-- Prove2me | Theorems.hex_e5.hex_e0.Thm_GlobalTheory_GKFactor_UnitaryInt_unip_mem_GLint
-- name    : GlobalTheory.GKFactor.UnitaryInt.unip_mem_GLint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:20.329416+00:00
-- url     : https://prove2.me/theorems/e5e0bec0-b170-5a17-8c8a-d8e20d30657c
-- title:
--   Unitary Int: unip mem GLint
-- statement:
--   The Unitary Int construction uses the unip mem GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L28-L41

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMulSimpleUIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKFactor GlobalTheory.GKFactor.UnitaryInt
open GlobalTheory.GKFactor
variable {L : Type} [Field L] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)

theorem GlobalTheory.GKFactor.UnitaryInt.unip_mem_GLint (O : Subring L) (g : GL (Fin n) L) (hg : g ∈ unipB L (Fin n))
    (h : ∀ i j, (M g) i j ∈ O) : g ∈ GLint (Fin n) O := by sorry
