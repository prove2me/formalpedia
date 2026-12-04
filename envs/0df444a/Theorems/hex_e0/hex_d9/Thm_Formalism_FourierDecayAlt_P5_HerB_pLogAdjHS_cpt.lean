-- Prove2me | Theorems.hex_e0.hex_d9.Thm_Formalism_FourierDecayAlt_P5_HerB_pLogAdjHS_cpt
-- name    : Formalism.FourierDecayAlt.P5.HerB.pLogAdjHS_cpt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:53.356871+00:00
-- url     : https://prove2.me/theorems/e0d98af7-9830-544b-a51d-4585cd32e382
-- title:
--   Her B: p Log Adj HS cpt
-- statement:
--   The Her B construction uses the p Log Adj HS cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsRealSmulRight.lean#L114-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsRealSmulRight.lean#L114-L172

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P5.HerB.pLogAdjHS_cpt (A Bf : ℂ → (Wq →L[ℂ] Wp)) (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A)
    (hA0 : (0 : ℂ) ∉ tsupport A) (hB : ContDiffOn ℝ 1 Bf {c | c ≠ 0}) :
    ∫ c, B.hsInner (c • dZv A c) (Bf c) / ((‖c‖ ^ 2 : ℝ) : ℂ) =
      -∫ c, B.hsInner (A c) (conj c • dZbv Bf c) / ((‖c‖ ^ 2 : ℝ) : ℂ) := by sorry
