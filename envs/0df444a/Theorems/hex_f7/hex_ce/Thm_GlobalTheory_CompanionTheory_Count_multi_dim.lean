-- Prove2me | Theorems.hex_f7.hex_ce.Thm_GlobalTheory_CompanionTheory_Count_multi_dim
-- name    : GlobalTheory.CompanionTheory.Count.multi_dim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T11:35:13.845411+00:00
-- url     : https://prove2.me/theorems/f7ce3fe6-4820-4ac5-8cf8-d974c1d2095d
-- title:
--   Count: multi dim
-- statement:
--   The Count construction uses the multi dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumDecayBound.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumDecayBound.lean#L81-L83

import Mathlib
import Definitions.hex_78.hex_64.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiDimensional
import Definitions.hex_78.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumDecayBound
import Theorems.hex_3a.hex_d0.Thm_UpperTheory_Reformulated_B_MultiDimensional_multi_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Count

theorem GlobalTheory.CompanionTheory.Count.multi_dim {P : Type} [Fintype P] (g : P → ℤ → ℝ≥0∞) :
    ∑' x : P → ℤ, ∏ p, g p (x p) ≤ ∏ p, ∑' n, g p n := by sorry
