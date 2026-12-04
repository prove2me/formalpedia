-- Prove2me | Theorems.hex_dd.hex_9d.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_charTower_eq_one_iff
-- name    : GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_charTower_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:14.541337+00:00
-- url     : https://prove2.me/theorems/dd9ddcd0-a2c0-5995-bab2-fd5070bbcda3
-- title:
--   Sen Tate Char: restrict Normal Hom char Tower eq one iff
-- statement:
--   The Sen Tate Char construction uses the restrict Normal Hom char Tower eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L66-L70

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

theorem GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_charTower_eq_one_iff (hη : Continuous η) (k : ℕ)
    [Normal K (charTower η k)] (σ : Gal(PadicAlgCl p/K)) :
    AlgEquiv.restrictNormalHom (charTower η k) σ = 1 ↔ η σ ∈ unitsOneAdd p k := by sorry
