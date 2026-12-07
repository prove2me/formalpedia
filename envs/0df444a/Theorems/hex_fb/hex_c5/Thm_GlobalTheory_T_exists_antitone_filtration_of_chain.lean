-- Prove2me | Theorems.hex_fb.hex_c5.Thm_GlobalTheory_T_exists_antitone_filtration_of_chain
-- name    : GlobalTheory.T.exists_antitone_filtration_of_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:15:55.563256+00:00
-- url     : https://prove2.me/theorems/fbc505dd-81a3-5ee5-bb15-a4c13068b034
-- title:
--   T: exists antitone filtration of chain
-- statement:
--   The T construction uses the exists antitone filtration of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFiltrationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFiltrationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_89.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltration
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_00.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltrationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_antitone_filtration_of_chain : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (R : ℕ → GRep k n → Prop) (Z : ℕ → Prop) (a b : ℕ) (X : GRep k n), Chain R Z a b X → ∃ F : ℕ → Subrepresentation X.ρ, Antitone F ∧ F a = ⊤ ∧ F b = ⊥ ∧ ∀ i, a ≤ i → i < b → (∃ A, R i A ∧ Nonempty ((subQuot (F i) (F (i + 1))).Equiv A.ρ)) ∨ (Z i ∧ F i = F (i + 1)) := by sorry
