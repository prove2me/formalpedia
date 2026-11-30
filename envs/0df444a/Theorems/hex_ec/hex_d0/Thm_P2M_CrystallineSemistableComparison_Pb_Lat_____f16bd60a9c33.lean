-- Prove2me | Theorems.hex_ec.hex_d0.Thm_P2M_CrystallineSemistableComparison_Pb_Lat_____f16bd60a9c33
-- name    : P2M_CrystallineSemistableComparison_Pb_Lat_____f16bd60a9c33
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:38.310854+00:00
-- url     : https://prove2.me/theorems/ecd0e069-2f7e-439a-95d0-eebc396c5d0d
-- title:
--   P2 M Crystalline Semistable Comparison Pb Lat     f16bd60a9c33: P2 M Crystalline Semistable Comparison Pb Lat     f16bd60a9c33
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Lat     f16bd60a9c33 construction uses the P2 M Crystalline Semistable Comparison Pb Lat     f16bd60a9c33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L84-L85

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_CrystallineSemistableComparison_Pb_Lat_____f16bd60a9c33 (h : DPClosed (ι f ξ l M) (γB f ξ)) {n : ℕ} {x : A f ξ l M} (hx : x ∈ I f ξ l M) :
    ι f ξ l M ((γ f ξ l M h).dpow n x) = (γB f ξ).dpow n (ι f ξ l M x) := by sorry

alias «CrystallineSemistableComparison».«Pb».«Lat».«ι_γ» := P2M_CrystallineSemistableComparison_Pb_Lat_____f16bd60a9c33
