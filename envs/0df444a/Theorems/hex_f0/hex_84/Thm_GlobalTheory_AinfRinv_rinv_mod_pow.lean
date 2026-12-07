-- Prove2me | Theorems.hex_f0.hex_84.Thm_GlobalTheory_AinfRinv_rinv_mod_pow
-- name    : GlobalTheory.AinfRinv.rinv_mod_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:08.270469+00:00
-- url     : https://prove2.me/theorems/f084105f-03c3-5518-a8c8-182293bb51d7
-- title:
--   Ainf Rinv: rinv mod pow
-- statement:
--   The Ainf Rinv construction uses the rinv mod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfRightInverseUpToPowModLPow.lean#L26-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfRightInverseUpToPowModLPow.lean#L26-L74

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_39.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimitStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_33.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZeroStatement
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEStabilityPropertiesStatement
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatPowDvdPerPowMod
import Definitions.hex_83.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisLimitLatticeTowerStatement
import Definitions.hex_ce.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LimitBreuilKisinBasisInvariantEtaleStatement
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapBreuilKisinMatrixStatement
import Definitions.hex_58.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MittagLefflerImageBreuilKisinModPowStatement
import Definitions.hex_71.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPreframeBoundedPolesStatement
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentCoefficientsAinfModPowStatement
import Definitions.hex_99.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfPrincipalIdealSaturatedClosedStatement
import Definitions.hex_12.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBasisOfEtaleInvariantBoundedPolesStatement
import Definitions.hex_fa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescendRightInverseStatement
import Definitions.hex_cc.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfRightInverseUpToPowModLPow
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
open GlobalTheory GlobalTheory.AinfRinv

theorem GlobalTheory.AinfRinv.rinv_mod_pow : ∀ (l : ℕ) [Fact l.Prime] (d d' n M : ℕ) (τ : Ainf l) (Y Y' : Matrix (Fin d) (Fin d) (Ainf l)) (A : Matrix (Fin d) (Fin d') (Ainf l)) (Q : Matrix (Fin d') (Fin d) (Ainf l)), IsUnit (inclW l τ) → IsUnit (Y.map (inclW l)) → Y * Y' = τ ^ M • (1 : Matrix (Fin d) (Fin d) (Ainf l)) → (∀ i j, (l : WCb l) ^ n ∣ (Y.map (inclW l) * (A * Q).map (inclW l) - inclW l τ ^ M • (1 : Matrix (Fin d) (Fin d) (WCb l))) i j) → ∀ i j, (l : Ainf l) ^ n ∣ (A * (Q * Y) - τ ^ M • (1 : Matrix (Fin d) (Fin d) (Ainf l))) i j := by sorry
