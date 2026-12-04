-- Prove2me | Theorems.hex_f0.hex_b5.Thm_GlobalTheory_T_exists_blockGroup_unipotentDoubleCosetCell_blockDiag_iff
-- name    : GlobalTheory.T.exists_blockGroup_unipotentDoubleCosetCell_blockDiag_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:57.48205+00:00
-- url     : https://prove2.me/theorems/f0b55e2e-46db-5022-b747-8fa226c5ce60
-- title:
--   T: exists block Group unipotent Double Coset Cell block Diag iff
-- statement:
--   The T construction uses the exists block Group unipotent Double Coset Cell block Diag iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockGroupUnipotentDoubleCosetCellBlockDiaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockGroupUnipotentDoubleCosetCellBlockDiaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockGroupUnipotentDoubleCosetCellBlockDia
import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockGroupUnipotentDoubleCosetCellBlockDiaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_blockGroup_unipotentDoubleCosetCell_blockDiag_iff : ∀ {F : Type} [NormedField F] {m : ℕ} (U : Subgroup (GL (Fin (m + 2)) F)), IsCompact (U : Set (GL (Fin (m + 2)) F)) → IsOpen (U : Set (GL (Fin (m + 2)) F)) → ∃ B : Subgroup (GL (Fin (m + 1)) F), IsCompact (B : Set (GL (Fin (m + 1)) F)) ∧ IsOpen (B : Set (GL (Fin (m + 1)) F)) ∧ (∀ b, GlobalTheory.JSW.KirFin.cor b ∈ U → b ∈ B) ∧ ∀ h₀ h : GL (Fin (m + 1)) F, GlobalTheory.JSW.KirFin.cor h ∈ GlobalTheory.JSW.Cut.cell (GlobalTheory.JSW.KirFin.cor h₀) (U : Set (GL (Fin (m + 2)) F)) ↔ h ∈ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin (m + 1)) F)) := by sorry
