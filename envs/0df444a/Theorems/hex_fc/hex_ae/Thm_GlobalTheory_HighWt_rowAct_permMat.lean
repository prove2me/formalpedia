-- Prove2me | Theorems.hex_fc.hex_ae.Thm_GlobalTheory_HighWt_rowAct_permMat
-- name    : GlobalTheory.HighWt.rowAct_permMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:56:00.710174+00:00
-- url     : https://prove2.me/theorems/fcae2311-a908-5655-be3d-6dd8a6ce41da
-- title:
--   High Wt: row Act perm Mat
-- statement:
--   The High Wt construction uses the row Act perm Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointRowWeightAntitoneOfMaxPotential.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointRowWeightAntitoneOfMaxPotential.lean#L36-L42

import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightAntitoneOfMaxPotential
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial
open GlobalTheory GlobalTheory.HighWt

theorem GlobalTheory.HighWt.rowAct_permMat {O : Type} [CommRing O] {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : MvPolynomial (Fin N × Fin N) O) :
    Formalism.GradedWeylDivisibility.rowAct O (n := N) (permMat σ) f = rename (fun v : Fin N × Fin N => (σ v.1, v.2)) f := by sorry
