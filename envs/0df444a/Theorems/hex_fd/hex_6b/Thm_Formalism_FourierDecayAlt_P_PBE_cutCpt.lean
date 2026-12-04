-- Prove2me | Theorems.hex_fd.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBE_cutCpt
-- name    : Formalism.FourierDecayAlt.P.PBE.cutCpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:53:46.30235+00:00
-- url     : https://prove2.me/theorems/fd6bf2ff-2814-5419-9bb5-bc5ab857d87f
-- title:
--   PBE: cut Cpt
-- statement:
--   The PBE construction uses the cut Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CccoefMono.lean#L185-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CccoefMono.lean#L185-L235

import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBE.cutCpt {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (χ : ℝ → ℝ) (ε : ℝ) (cut : ℕ → B.Mat P.k P.r → ℂ)
    (hχ : C6.IsCut0 χ) (hε : 0 < ε) (hf : B.CkOn ⊤ (B.GV P.k P.r) f)
    (hcut : ∀ n g, cut n g = ((Real.smoothTransition
      ((4 - ∑ i, ∑ j, Complex.normSq ((((n : ℝ) + 1)⁻¹ • g) i j)) / 3) : ℝ) : ℂ)) (n : ℕ) :
    KB.CptCoef Bs fun g => cut n g • D.cutF Bs χ f ε g := by sorry
