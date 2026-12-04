-- Prove2me | Theorems.hex_f6.hex_c0.Thm_GroundTheory_PAdicHodge_SenTateChar_sum_zpow_neg_le
-- name    : GroundTheory.PAdicHodge.SenTateChar.sum_zpow_neg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:45:39.988737+00:00
-- url     : https://prove2.me/theorems/f6c0bbd1-c16e-5f96-ad4b-6239af3ca1d0
-- title:
--   Sen Tate Char: sum zpow neg le
-- statement:
--   The Sen Tate Char construction uses the sum zpow neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L200-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L200-L214

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
omit [FiniteDimensional ℚ_[p] K]

theorem GroundTheory.PAdicHodge.SenTateChar.sum_zpow_neg_le (j : ℕ) :
    ∑ i ∈ Finset.range j, (p : ℝ) ^ (-(i : ℤ)) ≤ 2 - 2 * (p : ℝ) ^ (-(j : ℤ)) := by sorry
