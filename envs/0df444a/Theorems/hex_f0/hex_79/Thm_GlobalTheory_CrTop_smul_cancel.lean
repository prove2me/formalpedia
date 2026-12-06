-- Prove2me | Theorems.hex_f0.hex_79.Thm_GlobalTheory_CrTop_smul_cancel
-- name    : GlobalTheory.CrTop.smul_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:03.286558+00:00
-- url     : https://prove2.me/theorems/f079530c-37d4-597d-9703-f63cbffc133c
-- title:
--   Cr Top: smul cancel
-- statement:
--   The Cr Top construction uses the smul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrysOfCrystallineBreuilKisinFrame.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrysOfCrystallineBreuilKisinFrame.lean#L39-L44

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_68.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusPropertiesStatement
import Definitions.hex_fe.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisFrobeniusMatrixEqZeroOfDvdStatement
import Definitions.hex_ed.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisinStatement
import Definitions.hex_48.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineOfInvariantUnitBcrisMatrixStatement
import Definitions.hex_71.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPreframeBoundedPolesStatement
import Definitions.hex_6a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionExtendsToAinfDiscRings
import Definitions.hex_08.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefectStatement
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameAinfMatrixFrobeniusGaloisEqsStatement
import Definitions.hex_98.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantUnitMatrixBcrisFrameStatement
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallineBreuilKisinFrame
import Theorems.hex_ed.hex_43.Thm_GlobalTheory_FrobeniusDefect_smul_cancel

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
open GlobalTheory GlobalTheory.CrTop

theorem GlobalTheory.CrTop.smul_cancel {R : Type} [CommRing R] {c : R} (h : ∀ x : R, c * x = 0 → x = 0) {d : ℕ}
    {M M' : Matrix (Fin d) (Fin d) R} (hM : c • M = c • M') : M = M' := by sorry
