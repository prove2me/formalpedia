-- Prove2me | Theorems.hex_e7.hex_b8.Thm_GlobalTheory_T_eigenspaces_of_ring_homs_independent
-- name    : GlobalTheory.T.eigenspaces_of_ring_homs_independent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:46.541789+00:00
-- url     : https://prove2.me/theorems/e7b88920-495f-484d-bfcf-a53ba9d850d4
-- title:
--   T: eigenspaces of ring homs independent
-- statement:
--   The T construction uses the eigenspaces of ring homs independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenspacesOfRingHomsIndependentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenspacesOfRingHomsIndependentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependent
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenspaces_of_ring_homs_independent : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), Function.Injective (algebraMap O C) → iSupIndep (fun σ : Λ →+* O => eig C (⇑ρ) σ) := by sorry
