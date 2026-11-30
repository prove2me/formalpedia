-- Prove2me | Theorems.hex_ed.hex_b3.Thm_ThreeSum_LightBandPrimeConstruction_modulus_score_bound
-- name    : ThreeSum.LightBandPrimeConstruction.modulus_score_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:53:18.977948+00:00
-- url     : https://prove2.me/theorems/edb3251a-6364-449e-bd49-a20e02c6b572
-- title:
--   Light Band Prime Construction: modulus score bound
-- statement:
--   The Light Band Prime Construction construction uses the modulus score bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandPrimeConstruction.lean#L33-L46
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandPrimeConstruction.lean#L33-L46

import Definitions.hex_5e.hex_18.Def_Submission_ThreeSum_LightBandPrimeChain
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_LightPrimePool
import Definitions.hex_65.hex_60.Def_Submission_ThreeSum_ReportingHostRelocation
import Definitions.hex_45.hex_76.Def_Submission_ThreeSum_LightBandPrimeConstruction
import Definitions.hex_75.hex_4d.Def_WeightedCache3SUM_Alias_111f6fe33c50551c
import Theorems.hex_63.hex_45.Thm_ThreeSum_LightPrimeChain_modulus_score_bound
import Theorems.hex_10.hex_05.Thm_ThreeSum_PrimeChain_modulus_score_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightBandPrimeConstruction
open Light BandCandidateRows
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem ThreeSum.LightBandPrimeConstruction.modulus_score_bound {y nA nB nC g U : ℕ}
    (A B C : ℕ → ℤ) (rs : List Record) (levels : ℕ) (hy : 1 < y)
    (hA : ∀ i < nA, |A i| ≤ (U : ℤ))
    (hB : ∀ i < nB, |B i| ≤ (U : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (U : ℤ)) :
    (LightPrimePool.size y)^levels * BandWeightedScore.score
      (LightPrimePool.prime y) (LightPrimePool.size y)
      (modulus y nA nB nC g A B C rs levels) nA nB nC g A B C rs ≤
      (Nat.log y (3*U))^levels * BandWeightedScore.score
        (LightPrimePool.prime y) (LightPrimePool.size y) 1 nA nB nC g A B C rs := by sorry
