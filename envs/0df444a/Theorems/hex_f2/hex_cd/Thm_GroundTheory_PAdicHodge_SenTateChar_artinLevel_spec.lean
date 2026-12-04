-- Prove2me | Theorems.hex_f2.hex_cd.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_spec
-- name    : GroundTheory.PAdicHodge.SenTateChar.artinLevel_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:30:57.490505+00:00
-- url     : https://prove2.me/theorems/f2cd6b4c-9d13-5b09-9be3-a783e8c596b3
-- title:
--   Sen Tate Char: artin Level spec
-- statement:
--   The Sen Tate Char construction uses the artin Level spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L24-L41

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

theorem GroundTheory.PAdicHodge.SenTateChar.artinLevel_spec {n : ℕ} (h : artinImage K η n ≠ ⊥) :
    artinImage K η n ≤ unitsOneAdd p (artinLevel K η n) ∧
      ∃ a ∈ artinImage K η n, a ∉ unitsOneAdd p (artinLevel K η n + 1) := by sorry
