-- Prove2me | Theorems.hex_e5.hex_89.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibKer_continuous_topP
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.FibKer.continuous_topP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:09.174835+00:00
-- url     : https://prove2.me/theorems/e5897678-a0d1-5ceb-b5ef-149fa83f261f
-- title:
--   Fib Ker: continuous top P
-- statement:
--   The Fib Ker construction uses the continuous top P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactCosetSet.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactCosetSet.lean#L28-L29

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
variable {k : Type}

theorem GlobalTheory.CompanionTheory.BZPsiPG.FibKer.continuous_topP [TopologicalSpace k] (i t : ℕ) : Continuous (topP (k := k) i t) := by sorry
