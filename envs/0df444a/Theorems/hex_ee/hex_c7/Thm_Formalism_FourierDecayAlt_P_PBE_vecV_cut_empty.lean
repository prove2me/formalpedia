-- Prove2me | Theorems.hex_ee.hex_c7.Thm_Formalism_FourierDecayAlt_P_PBE_vecV_cut_empty
-- name    : Formalism.FourierDecayAlt.P.PBE.vecV_cut_empty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:42.861842+00:00
-- url     : https://prove2.me/theorems/eec7aff7-f391-53c6-a2f4-db8c8fe92416
-- title:
--   PBE: vec V cut empty
-- statement:
--   The PBE construction uses the vec V cut empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L592-L623
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L592-L623

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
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

theorem Formalism.FourierDecayAlt.P.PBE.vecV_cut_empty : ∃ c₃ : ℝ, ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (q : C.LPt) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (A b₀ : ℝ)
    (cut : ℕ → B.Mat k r → ℂ),
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ A → B.CCle A 0 F b₀ →
    B.CkOn ⊤ (B.GV k r) F → (∀ n g, cut n g = 1 - P.JCx2.pdPsi ((n : ℝ) + 1) g) →
    Tendsto (fun n => D.vecV Bs ν' m₀ (fun g => cut n g • F g) q) atTop (𝓝 (D.vecV Bs ν' m₀ F q)) := by sorry
