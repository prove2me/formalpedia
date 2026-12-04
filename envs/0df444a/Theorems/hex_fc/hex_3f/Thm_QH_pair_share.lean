-- Prove2me | Theorems.hex_fc.hex_3f.Thm_QH_pair_share
-- name    : QH.pair_share
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:54.911487+00:00
-- url     : https://prove2.me/theorems/fc3f0980-ae89-5052-b763-f9317bb40e53
-- title:
--   QH: pair share
-- statement:
--   The QH construction uses the pair share property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/PairShare.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/PairShare.lean#L26-L52

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicArithmetic_MeanSquareBounds_Stage1Succ
import Definitions.hex_e4.hex_6f.Def_Development_AutomorphicArithmetic_MeanSquareBounds_CharOf
import Definitions.hex_ae.hex_c1.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PairShare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open QH

theorem QH.pair_share :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε τ K η : ℝ) (N₀ : ℕ), 0 < ε → ε < 1 / 52 → 0 < τ → 1 ≤ K → 0 < η → 0 < N₀ → ∃ Y₀ : ℝ, ∀ Y ≥ Y₀,
      ∀ X z' : ℝ, X ≤ Y ^ K → Y ^ (ε / 5) * Real.log Y ^ 2 ≤ z' → z' ≤ K ^ 2 * (Y ^ (ε / 5) * Real.log Y ^ 2) →
      ∃ G₁ ⊆ primePairSetFirst (Y ^ (ε / 5)), 0 < (primePairSetFirst (Y ^ (ε / 5))).card ∧ (1 - η) * (primePairSetFirst (Y ^ (ε / 5))).card ≤ G₁.card ∧ ∀ q ∈ G₁,
        GoodQ N₀ C τ Y X (Y ^ (ε / 5)) q ∧ ∃ G₂ ⊆ primeSetTwoBounds (Y ^ (ε / 5)) z' q, 0 < (primeSetTwoBounds (Y ^ (ε / 5)) z' q).card ∧
          (1 - η) * (primeSetTwoBounds (Y ^ (ε / 5)) z' q).card ≤ G₂.card ∧ ∀ d ∈ G₂, GoodD N₀ C τ Y X (Y ^ (ε / 5)) z' q d := by sorry
