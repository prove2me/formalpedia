-- Prove2me | Theorems.hex_e2.hex_5f.Thm_GlobalTheory_exists_finite_topologicalKrullDim_inter_add_one_le
-- name    : GlobalTheory.exists_finite_topologicalKrullDim_inter_add_one_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:11:00.406551+00:00
-- url     : https://prove2.me/theorems/e25fd888-2f69-59e4-a318-e7a0e4667e70
-- title:
--   Global Theory: exists finite topological Krull Dim inter add one le
-- statement:
--   The Global Theory construction uses the exists finite topological Krull Dim inter add one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetDimDropClosed.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetDimDropClosed.lean#L10-L21

import Mathlib
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_6c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TopologicalSpace
open GlobalTheory

theorem GlobalTheory.exists_finite_topologicalKrullDim_inter_add_one_le {T : Type} [TopologicalSpace T]
    [NoetherianSpace T] [QuasiSober T] (Z : Set T) (hZ : IsClosed Z) :
    ∃ S : Set T, S.Finite ∧ ∀ C : Set T, IsClosed C → Disjoint S C →
      topologicalKrullDim (Z ∩ C : Set T) + 1 ≤ topologicalKrullDim Z := by sorry
