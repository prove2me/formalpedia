-- Prove2me | Theorems.hex_f3.hex_cb.Thm_GroundTheory_PAdicHodge_SenTateChar_artinImage_le_of_conductor_le
-- name    : GroundTheory.PAdicHodge.SenTateChar.artinImage_le_of_conductor_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:22:02.755929+00:00
-- url     : https://prove2.me/theorems/f3cb61e3-bfd6-5740-bb37-43e0ad08db5c
-- title:
--   Sen Tate Char: artin Image le of conductor le
-- statement:
--   The Sen Tate Char construction uses the artin Image le of conductor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L186-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L186-L193

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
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
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
variable {η}
variable (η)
variable {η}
variable (K) [FiniteDimensional ℚ_[p] K]
variable {K}

theorem GroundTheory.PAdicHodge.SenTateChar.artinImage_le_of_conductor_le (hη : Continuous η) [FiniteDimensional K (charTower η 2)]
    [IsAbelianGalois K (charTower η 2)] {n : ℕ} (hn : conductor (charTower η 2) ≤ n) :
    artinImage K η n ≤ unitsOneAdd p 2 := by sorry
