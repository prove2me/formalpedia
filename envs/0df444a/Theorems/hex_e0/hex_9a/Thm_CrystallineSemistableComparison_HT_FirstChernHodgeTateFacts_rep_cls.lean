-- Prove2me | Theorems.hex_e0.hex_9a.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_rep_cls
-- name    : CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.rep_cls
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:51:05.06462+00:00
-- url     : https://prove2.me/theorems/e09ae0e4-9973-55e6-9f61-5a66133e075f
-- title:
--   First Chern Hodge Tate Facts: rep cls
-- statement:
--   The First Chern Hodge Tate Facts construction uses the rep cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernHodgeTateCompat.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernHodgeTateCompat.lean#L44-L48

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {A : C ⥤ CommAlgCat.{0} R}
  {A' : C' ⥤ CommAlgCat.{0} R'} {σ : R →+* R'}

theorem CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.rep_cls {F : C ⥤ ModuleCat.{0} R} {a' b' : IdF A'} (m : CH.Mor F (sq a' b') σ) {n : ℕ} (f : CH.Cn F n) (hf : CH.d _ n f = 0)
    (z' : ∀ s : ComposableArrows C' n, A'.obj (s.obj (Fin.last n)))
    (h : ∀ s, (show sqM a' b' _ from m.τ _ (f (s ⋙ m.G))).1 = Ideal.Quotient.mk _ (z' s)) :
    Rep a' b' z' (m.pull n ((CH.cx F).cls f hf)) := by sorry
