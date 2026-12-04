-- Prove2me | Theorems.hex_f2.hex_3f.Thm_P2M_GlobalTheory_WeakClosed_TiltUnif__root_sub_pow__fe9078a6f062
-- name    : P2M_GlobalTheory_WeakClosed_TiltUnif__root_sub_pow__fe9078a6f062
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:49:31.391481+00:00
-- url     : https://prove2.me/theorems/f23f1661-4443-56b9-9b14-f93afcbf0a7f
-- title:
--   P2 M Global Theory Weak Closed Tilt Unif  root sub pow  fe9078a6f062: P2 M Global Theory Weak Closed Tilt Unif  root sub pow  fe9078a6f062
-- statement:
--   The P2 M Global Theory Weak Closed Tilt Unif  root sub pow  fe9078a6f062 construction uses the P2 M Global Theory Weak Closed Tilt Unif  root sub pow  fe9078a6f062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonRootSubOneIsPseudoUniformizerTilt.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonRootSubOneIsPseudoUniformizerTilt.lean#L15-L23

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_bf.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonRootSubOneIsPseudoUniformizerTilt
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
noncomputable section
open GlobalTheory GlobalTheory.WeakClosed GlobalTheory.WeakClosed.TiltUnif

theorem P2M_GlobalTheory_WeakClosed_TiltUnif__root_sub_pow__fe9078a6f062 {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (j : ℕ) :
    (AI.εroot j - 1) ^ l ^ j = AI.ε - 1 := by sorry

alias «GlobalTheory».«WeakClosed».«TiltUnif».«εroot_sub_pow'» := P2M_GlobalTheory_WeakClosed_TiltUnif__root_sub_pow__fe9078a6f062
