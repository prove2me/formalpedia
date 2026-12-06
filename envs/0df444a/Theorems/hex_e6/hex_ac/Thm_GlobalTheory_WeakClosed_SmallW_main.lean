-- Prove2me | Theorems.hex_e6.hex_ac.Thm_GlobalTheory_WeakClosed_SmallW_main
-- name    : GlobalTheory.WeakClosed.SmallW.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:53:05.540787+00:00
-- url     : https://prove2.me/theorems/e6acc54e-e3e4-5095-bb6b-268e5a8c487f
-- title:
--   Small W: main
-- statement:
--   The Small W construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerRootPowIdealsTendstoZeroWeakTop.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerRootPowIdealsTendstoZeroWeakTop.lean#L39-L40

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_6b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeaklySmallStatement
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonRootSubOneIsPseudoUniformizerTiltStatement
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighPowCoeffMemSpanPowStatement
import Definitions.hex_cc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootPowIdealsTendstoZeroWeakTop
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_d9.hex_56.Thm_GlobalTheory_WeakClosed_TiltUnif_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.WeakClosed GlobalTheory.WeakClosed.SmallW

theorem GlobalTheory.WeakClosed.SmallW.main : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (s : ℕ), letI := wTop l; ∀ U ∈ 𝓝 (0 : WCb l), ∃ k : ℕ, ∀ z : Ainf l, inclW l ((WittVector.teichmuller l (AI.εroot s) - 1) ^ k * z) ∈ U := by sorry
