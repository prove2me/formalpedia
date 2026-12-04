-- Prove2me | Theorems.hex_ed.hex_28.Thm_CrystallineSemistableComparison_PAlg_PdOk_acris_positive_filtration
-- name    : CrystallineSemistableComparison.PAlg.PdOk.acris_positive_filtration
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:21.55599+00:00
-- url     : https://prove2.me/theorems/ed283e5e-042e-52ea-bbac-0eba0947e70e
-- title:
--   Pd Ok: acris positive filtration
-- statement:
--   The Pd Ok construction uses the acris positive filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean#L67-L72

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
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

theorem CrystallineSemistableComparison.PAlg.PdOk.acris_positive_filtration {f : A.A →+* B.A} (h : PdOk f) (h1 : ∀ x ∈ A.Fil0 1, h.acr0 x ∈ B.PFil0) :
    ∀ x ∈ A.PFil0, h.acr0 x ∈ B.PFil0 := by sorry
