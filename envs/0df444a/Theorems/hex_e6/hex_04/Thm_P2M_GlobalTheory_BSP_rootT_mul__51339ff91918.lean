-- Prove2me | Theorems.hex_e6.hex_04.Thm_P2M_GlobalTheory_BSP_rootT_mul__51339ff91918
-- name    : P2M_GlobalTheory_BSP_rootT_mul__51339ff91918
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:04.675752+00:00
-- url     : https://prove2.me/theorems/e604c131-0e6c-522f-9b0b-6d50782e85dc
-- title:
--   P2 M Global Theory BSP root T mul  51339ff91918: P2 M Global Theory BSP root T mul  51339ff91918
-- statement:
--   The P2 M Global Theory BSP root T mul  51339ff91918 construction uses the P2 M Global Theory BSP root T mul  51339ff91918 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisMovesFlatByUnitRoot.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisMovesFlatByUnitRoot.lean#L17-L25

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_8c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltOfTiltRootFlatAlgebraicAndGaloisFix
import Definitions.hex_26.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTransitiveOnPrimePowerRootSystems
import Definitions.hex_67.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrimeUniformizerClass
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fe.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisMovesFlatByUnitRoot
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
open GlobalTheory GlobalTheory.BSP

theorem P2M_GlobalTheory_BSP_rootT_mul__51339ff91918 {l : ℕ} [Fact l.Prime] (a b : Per.Fl l) (n : ℕ) :
    GlobalTheory.MemLoc.rootT (a * b) n = GlobalTheory.MemLoc.rootT a n * GlobalTheory.MemLoc.rootT b n := by sorry

alias «GlobalTheory».«BSP».«rootT_mul'» := P2M_GlobalTheory_BSP_rootT_mul__51339ff91918
