-- Prove2me | Theorems.hex_ea.hex_be.Thm_Formalism_FourierDecayAlt_P_S3dx6_sideA
-- name    : Formalism.FourierDecayAlt.P.S3dx6.sideA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:00:03.449986+00:00
-- url     : https://prove2.me/theorems/eabe1277-0d1a-559d-a15f-df1120f4c3b3
-- title:
--   S3dx6: side A
-- statement:
--   The S3dx6 construction uses the side A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralAdjoint.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralAdjoint.lean#L63-L86

import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso
import Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.FourierDecayAlt.P.S3dx6.sideA {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    {σ : Mx k r → (H →L[ℂ] H)} (hU : PI.WBL.Cv.SigU σ) {μW μN : Measure (Mt k r)}
    (hW : B.IsHaarOn (UWset k r z) μW) (hN : B.IsHaarOn (Nset k r) μN) (w0 a : H) {t : Mx k r}
    (ht : t ∈ UH (Hpk k r)) (hI : Integrable (beInt z c π σ (σ t w0) a) (μW.prod μN)) :
    Integrable (aInt z c π σ w0 a t) (μW.prod μN) ∧
      ∫ p, aInt z c π σ w0 a t p ∂(μW.prod μN) = be z c π σ μW μN (σ t w0) a := by sorry
