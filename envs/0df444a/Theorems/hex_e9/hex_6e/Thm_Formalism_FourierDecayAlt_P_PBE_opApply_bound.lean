-- Prove2me | Theorems.hex_e9.hex_6e.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_bound
-- name    : Formalism.FourierDecayAlt.P.PBE.opApply_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:38.243284+00:00
-- url     : https://prove2.me/theorems/e96eee2c-6352-5c41-b522-833d43a593d1
-- title:
--   PBE: op Apply bound
-- statement:
--   The PBE construction uses the op Apply bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L338-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L338-L442

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_ea.hex_69.Thm_NFOne_nf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBE.opApply_bound (Bs : B.RealPlaceData k r Wp Wq) {nf : ℕ} (fib : Fin nf → B.Mat k r → C6.EndH Wp Wq)
    (hfib : ∀ j, C6.FibBound Bs (fib j)) {o κ : ℕ} {Θ : B.DiffOp k r Wp Wq} (hΘ : C6.InDDPlus Bs fib ∅ o κ Θ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : B.Mat k r → (Wq →L[ℂ] Wp)) (A b : ℝ), B.CCle A o G b →
      ∀ g ∈ B.GV k r, ε₀ ≤ Gf k r Bs.z Bs.z' g →
        ‖B.opApply Θ G g‖ ≤ K * b * B.gN g ^ ((κ : ℝ) + 3 * ((r : ℝ) + 1) * o - A) := by sorry
