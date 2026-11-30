-- Prove2me | Theorems.hex_e8.hex_31.Thm_GlobalTheory_T_exists_clifford_lowest_vector
-- name    : GlobalTheory.T.exists_clifford_lowest_vector
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:14:37.135373+00:00
-- url     : https://prove2.me/theorems/e8318b74-6d76-5f90-bd2f-950dc91bd671
-- title:
--   T: exists clifford lowest vector
-- statement:
--   The T construction uses the exists clifford lowest vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVectorStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVectorStatement.lean#L9-L11

import Mathlib
import Definitions.hex_4d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVector
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_clifford_lowest_vector : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (c : Fin n → Fin n → Matrix ι ι ℂ),
    IsCliff c ∧ ∃ q : ι → ℂ, q ≠ 0 ∧ ∀ a b, a < b → c b a *ᵥ q = 0 := by sorry
