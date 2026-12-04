-- Prove2me | Theorems.hex_ee.hex_37.Thm_GroundTheory_PAdicHodge_SenTateChar_card_upperRamificationGroup_charTower
-- name    : GroundTheory.PAdicHodge.SenTateChar.card_upperRamificationGroup_charTower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:21.428699+00:00
-- url     : https://prove2.me/theorems/ee37f47e-5dea-564b-b301-0ad78efe45ef
-- title:
--   Sen Tate Char: card upper Ramification Group char Tower
-- statement:
--   The Sen Tate Char construction uses the card upper Ramification Group char Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L148-L157

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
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
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem GroundTheory.PAdicHodge.SenTateChar.card_upperRamificationGroup_charTower (hη : Continuous η)
    (hA : ∀ n, artinImage K η n ≠ ⊥) {k n' : ℕ} (h2 : 2 ≤ artinLevel K η n')
    (hk : artinLevel K η n' ≤ k)
    [FiniteDimensional K (charTower η k)] [IsAbelianGalois K (charTower η k)] :
    Nat.card (upperRamificationGroup K (charTower η k) n') = p ^ (k - artinLevel K η n') := by sorry
