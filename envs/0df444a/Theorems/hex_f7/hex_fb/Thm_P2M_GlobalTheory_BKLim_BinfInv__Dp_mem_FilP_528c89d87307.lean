-- Prove2me | Theorems.hex_f7.hex_fb.Thm_P2M_GlobalTheory_BKLim_BinfInv__Dp_mem_FilP_528c89d87307
-- name    : P2M_GlobalTheory_BKLim_BinfInv__Dp_mem_FilP_528c89d87307
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:57.510596+00:00
-- url     : https://prove2.me/theorems/f7fb067b-fcf1-532e-998d-d201e96663db
-- title:
--   P2 M Global Theory BKLim Binf Inv  Dp mem Fil P 528c89d87307: P2 M Global Theory BKLim Binf Inv  Dp mem Fil P 528c89d87307
-- statement:
--   The P2 M Global Theory BKLim Binf Inv  Dp mem Fil P 528c89d87307 construction uses the P2 M Global Theory BKLim Binf Inv  Dp mem Fil P 528c89d87307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinLatticeFrameLimitGaloisInvariant.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinLatticeFrameLimitGaloisInvariant.lean#L55-L57

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfProperties
import Definitions.hex_b9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadicStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_56.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeFrameLimitGaloisInvariant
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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.BinfInv

theorem P2M_GlobalTheory_BKLim_BinfInv__Dp_mem_FilP_528c89d87307 {l : ℕ} [Fact l.Prime] (g : Per.Gq l) (m : ℕ) {x : Per.BdRp l}
    (hx : x ∈ Per.FilP l m) : Per.σDp g x ∈ Per.FilP l m := by sorry

alias «GlobalTheory».«BKLim».«BinfInv».«σDp_mem_FilP» := P2M_GlobalTheory_BKLim_BinfInv__Dp_mem_FilP_528c89d87307
