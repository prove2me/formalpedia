-- Prove2me | Theorems.hex_ee.hex_ab.Thm_GlobalTheory_EisDist_dist_roots
-- name    : GlobalTheory.EisDist.dist_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:16.397503+00:00
-- url     : https://prove2.me/theorems/eeaba46d-6e04-4cb1-9d71-e90b0b7edfdf
-- title:
--   Eis Dist: dist roots
-- statement:
--   The Eis Dist construction uses the dist roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L179-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L179-L232

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist

theorem GlobalTheory.EisDist.dist_roots (p M : ℕ) {K : Type} [Field K] [CharZero K] (ζ : K) (hζ : IsPrimitiveRoot ζ (p * M)) (hp : 0 < p)
    (hM : 0 < M) (a : ℤ) (ha : ¬ (M : ℤ) ∣ a) :
    ∑ i ∈ range p, (1 / 2 : K) * (1 + ζ ^ (a + M * i)) / (1 - ζ ^ (a + M * i)) =
      (p : K) * ((1 / 2 : K) * (1 + (ζ ^ p) ^ a) / (1 - (ζ ^ p) ^ a)) := by sorry
