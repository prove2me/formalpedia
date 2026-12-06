-- Prove2me | Theorems.hex_e7.hex_46.Thm_GlobalTheory_T_eisenstein_pow_dvd_of_bdRPlus_dvd
-- name    : GlobalTheory.T.eisenstein_pow_dvd_of_bdRPlus_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:48:05.461598+00:00
-- url     : https://prove2.me/theorems/e746fa84-397d-561a-8333-de517a48afe8
-- title:
--   T: eisenstein pow dvd of bd RPlus dvd
-- statement:
--   The T construction uses the eisenstein pow dvd of bd RPlus dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinPowDvdOfBdRPlusDvdStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinPowDvdOfBdRPlusDvdStatement.lean#L12-L13

import Mathlib
import Definitions.hex_07.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowDvdOfBdRPlusDvd
import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowDvdOfBdRPlusDvdStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_pow_dvd_of_bdRPlus_dvd : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), aDp l (bk.ev bk.E) ≠ 0 ∧ ∀ (m : ℕ) (s : bk.S), aDp l (bk.ev bk.E) ^ m ∣ aDp l (bk.ev s) → bk.E ^ m ∣ s := by sorry
