-- Prove2me | Theorems.hex_fb.hex_15.Thm_GlobalTheory_BKLim_DRLim_map_mk_eq_zero
-- name    : GlobalTheory.BKLim.DRLim.map_mk_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:10:25.83526+00:00
-- url     : https://prove2.me/theorems/fb15b544-120c-5d6b-95a4-af540114b7db
-- title:
--   DRLim: map mk eq zero
-- statement:
--   The DRLim construction uses the map mk eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDROfLinks.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDROfLinks.lean#L62-L65

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_8c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBetaBoundedDenominatorsStatement
import Definitions.hex_78.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinQuotientEisensteinCompactnessStatement
import Definitions.hex_1f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvLiftStatement
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_26.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeFrameCocyclesLinkedStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDROfLinks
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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.DRLim
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem GlobalTheory.BKLim.DRLim.map_mk_eq_zero {R : Type} [CommRing R] {m n : Type} (I : Ideal R) (M : Matrix m n R) :
    M.map (Ideal.Quotient.mk I) = 0 ↔ ∀ i j, M i j ∈ I := by sorry
