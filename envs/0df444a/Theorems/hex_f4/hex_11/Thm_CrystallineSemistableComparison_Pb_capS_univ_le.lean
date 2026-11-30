-- Prove2me | Theorems.hex_f4.hex_11.Thm_CrystallineSemistableComparison_Pb_capS_univ_le
-- name    : CrystallineSemistableComparison.Pb.capS_univ_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:26.883466+00:00
-- url     : https://prove2.me/theorems/f41163e3-e039-5248-ab79-7bc0e1bf5f0c
-- title:
--   Pb: cap S univ le
-- statement:
--   The Pb construction uses the cap S univ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/CechDefs.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/CechDefs.lean#L34-L36

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem CrystallineSemistableComparison.Pb.capS_univ_le {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → ObjectProperty C) (S : Finset ι) :
    capS U Finset.univ ≤ capS U S := by sorry
