-- Prove2me | Theorems.hex_fe.hex_ee.Thm_GlobalTheory_Unf_DoubleSum_pointwise
-- name    : GlobalTheory.Unf.DoubleSum.pointwise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:18.900487+00:00
-- url     : https://prove2.me/theorems/feeeb9f1-ef49-5f2d-a780-f5e65dba789c
-- title:
--   Double Sum: pointwise
-- statement:
--   The Double Sum construction uses the pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleSumWeightedBound.lean#L28-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleSumWeightedBound.lean#L28-L82

import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleSumWeightedBound
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
variable {D : D7}
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.DoubleSum

theorem GlobalTheory.Unf.DoubleSum.pointwise (θ : InfFam D) {a b c e : ℕ} (K : Set (Mx D a b)) (K' : Set (Mx D c e)) (N N' n : ℕ) (hn : 0 < n)
    (B : ℝ≥0∞) (F : ratMx D a b → ratMx D c e → ℝ≥0∞)
    (hF : ∀ x y, F x y ≠ 0 → InBox K (n • (x : Mx D a b)) ∧ InBox K' (n • (y : Mx D c e)))
    (h1 : ∀ x y, F x y * ENNReal.ofReal ((1 + realSize θ (x : Mx D a b)) ^ (N + N')) ≤ B)
    (h2 : ∀ x y, F x y * ENNReal.ofReal ((1 + realSize θ (y : Mx D c e)) ^ (N + N')) ≤ B) (x : ratMx D a b) (y : ratMx D c e) :
    F x y ≤ (n : ℝ≥0∞) ^ (N + N') * B * (ENNReal.ofReal (maj θ K N (n • (x : Mx D a b))) *
      ENNReal.ofReal (maj θ K' N' (n • (y : Mx D c e)))) := by sorry
