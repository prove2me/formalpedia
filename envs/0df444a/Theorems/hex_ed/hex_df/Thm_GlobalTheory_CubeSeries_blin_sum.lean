-- Prove2me | Theorems.hex_ed.hex_df.Thm_GlobalTheory_CubeSeries_blin_sum
-- name    : GlobalTheory.CubeSeries.blin_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:14:12.593833+00:00
-- url     : https://prove2.me/theorems/eddf5ae0-be70-5d75-af35-934f61b2e959
-- title:
--   Cube Series: blin sum
-- statement:
--   The Cube Series construction uses the blin sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L80-L82

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPderivOfBlinKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CubeSeries
open MvPowerSeries GlobalTheory.RayHoriz.CubeNorm
variable {S : Type} [CommRing S] {ρ : Type}
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']
variable [Finite ρ]
variable [Finite K] (M : K → K' → ℤ) (v : K' → ℤ)

theorem GlobalTheory.CubeSeries.blin_sum {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (K × ρ) S) :
    blin M (∑ i ∈ s, F i) = ∑ i ∈ s, blin M (F i) := by sorry
