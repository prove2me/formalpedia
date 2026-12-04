-- Prove2me | Theorems.hex_e3.hex_3c.Thm_P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060
-- name    : P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:52:21.243885+00:00
-- url     : https://prove2.me/theorems/e33cf413-2c33-58b7-b1c3-3717374998be
-- title:
--   P2 M Crystalline Semistable Comparison Pb Kap pull R id  d2398ceb0060: P2 M Crystalline Semistable Comparison Pb Kap pull R id  d2398ceb0060
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Kap pull R id  d2398ceb0060 construction uses the P2 M Crystalline Semistable Comparison Pb Kap pull R id  d2398ceb0060 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/GaloisCupProducts/NmHONmPullBBMap.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/GaloisCupProducts/NmHONmPullBBMap.lean#L51-L65

import Mathlib
import Definitions.hex_c2.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomPullGoodRHof
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap

theorem P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060 : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) (x : HdR p n),
    pullR n (𝟙 X) (Category.id_comp p) x = x := by sorry

alias «CrystallineSemistableComparison».«Pb».«Kap».«pullR_id'» := P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060
