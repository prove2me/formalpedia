-- Prove2me | Theorems.hex_f5.hex_f6.Thm_P2M_GlobalTheory_BKLim_BetaBd_dvd__A_ev_sub_49dda4036322
-- name    : P2M_GlobalTheory_BKLim_BetaBd_dvd__A_ev_sub_49dda4036322
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:03.671608+00:00
-- url     : https://prove2.me/theorems/f5f67e58-9986-5017-a77f-32a42663f5d1
-- title:
--   P2 M Global Theory BKLim Beta Bd dvd  A ev sub 49dda4036322: P2 M Global Theory BKLim Beta Bd dvd  A ev sub 49dda4036322
-- statement:
--   The P2 M Global Theory BKLim Beta Bd dvd  A ev sub 49dda4036322 construction uses the P2 M Global Theory BKLim Beta Bd dvd  A ev sub 49dda4036322 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDvdBound.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDvdBound.lean#L27-L29

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvdBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.BetaBd
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem P2M_GlobalTheory_BKLim_BetaBd_dvd__A_ev_sub_49dda4036322 (bk : BK K) (g : ↥(GK K)) (s : bk.S) :
    bk.ev bk.E ∣ Per.σA (g : GQ l) (bk.ev s) - bk.ev s := by sorry

alias «GlobalTheory».«BKLim».«BetaBd».«dvd_σA_ev_sub» := P2M_GlobalTheory_BKLim_BetaBd_dvd__A_ev_sub_49dda4036322
