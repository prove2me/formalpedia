-- Prove2me | Theorems.hex_ff.hex_2e.Thm_CrystallineSemistableComparison_Pb_ra_tpow_single_pow
-- name    : CrystallineSemistableComparison.Pb.ra_tpow_single_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:49.142442+00:00
-- url     : https://prove2.me/theorems/ff2e0a7f-d565-5414-8d7c-9af7ef358664
-- title:
--   Pb: ra tpow single pow
-- statement:
--   The Pb construction uses the ra tpow single pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RaTpowSinglePow.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RaTpowSinglePow.lean#L42-L44

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}

theorem CrystallineSemistableComparison.Pb.ra_tpow_single_pow {d : ℕ} (t : Fin d → Rˣ) (k : Fin d) (z : ℤ) (N : ℕ) :
    tpow t (Pi.single k z) ^ N = tpow t (Pi.single k (z * N)) := by sorry
