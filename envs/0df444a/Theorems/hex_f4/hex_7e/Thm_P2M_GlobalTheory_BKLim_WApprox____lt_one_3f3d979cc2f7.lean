-- Prove2me | Theorems.hex_f4.hex_7e.Thm_P2M_GlobalTheory_BKLim_WApprox____lt_one_3f3d979cc2f7
-- name    : P2M_GlobalTheory_BKLim_WApprox____lt_one_3f3d979cc2f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:41.128853+00:00
-- url     : https://prove2.me/theorems/f47ed81d-2621-5f47-b9c8-e39191893863
-- title:
--   P2 M Global Theory BKLim WApprox    lt one 3f3d979cc2f7: P2 M Global Theory BKLim WApprox    lt one 3f3d979cc2f7
-- statement:
--   The P2 M Global Theory BKLim WApprox    lt one 3f3d979cc2f7 construction uses the P2 M Global Theory BKLim WApprox    lt one 3f3d979cc2f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCongrPowE.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCongrPowE.lean#L15-L18

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Definitions.hex_52.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongrPowE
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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.WApprox

theorem P2M_GlobalTheory_BKLim_WApprox____lt_one_3f3d979cc2f7 {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K) : bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BKLim».«WApprox».«ρ₀_lt_one» := P2M_GlobalTheory_BKLim_WApprox____lt_one_3f3d979cc2f7
