-- Prove2me | Theorems.hex_e3.hex_ca.Thm_GlobalTheory_OddFrame_le_pmSub
-- name    : GlobalTheory.OddFrame.le_pmSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:02.13963+00:00
-- url     : https://prove2.me/theorems/e3ca5ecb-8c78-4122-89a9-d89004a5a1e0
-- title:
--   Odd Frame: le pm Sub
-- statement:
--   The Odd Frame construction uses the le pm Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlusMinusCosetRepresentativesTwoMulCard.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlusMinusCosetRepresentativesTwoMulCard.lean#L34-L36

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.le_pmSub (Γ : Subgroup SL(2, ℤ)) : Γ ≤ pmSub Γ := by sorry
