-- Prove2me | Theorems.hex_e6.hex_90.Thm_CrystallineSemistableComparison_PAlg_twist_acrisZero_preserves_filtration
-- name    : CrystallineSemistableComparison.PAlg.twist_acrisZero_preserves_filtration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:33:08.563074+00:00
-- url     : https://prove2.me/theorems/e6903025-c19a-5bad-b88a-edb06bbfa408
-- title:
--   PAlg: twist acris Zero preserves filtration
-- statement:
--   The PAlg construction uses the twist acris Zero preserves filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean#L74-L80

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_cc.hex_5e.Thm_GlobalTheory_CompanionTheory_TwFil_twist_acrisZero_preserves_filtration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
variable {A} {B : PAlg l}

theorem CrystallineSemistableComparison.PAlg.twist_acrisZero_preserves_filtration (f : A ⟶ B) (r : ℕ) : ∀ x ∈ A.Fil0 r, (pdOk_hom f).acr0 x ∈ B.Fil0 r := by sorry
