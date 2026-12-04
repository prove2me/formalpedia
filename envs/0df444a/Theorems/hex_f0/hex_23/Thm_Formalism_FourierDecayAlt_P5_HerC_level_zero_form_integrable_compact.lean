-- Prove2me | Theorems.hex_f0.hex_23.Thm_Formalism_FourierDecayAlt_P5_HerC_level_zero_form_integrable_compact
-- name    : Formalism.FourierDecayAlt.P5.HerC.level_zero_form_integrable_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:04:36.96443+00:00
-- url     : https://prove2.me/theorems/f023d23b-26ef-5749-8420-d899b1f74471
-- title:
--   Her C: level zero form integrable compact
-- statement:
--   The Her C construction uses the level zero form integrable compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelZeroFormIntegrableCompact.lean#L43-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelZeroFormIntegrableCompact.lean#L43-L73

import Definitions.hex_73.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfStepParts2
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_29.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroFormIntegrableCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P5.HerC.level_zero_form_integrable_compact (D : B.RealPlaceData k r Wp Wq) (μ : Measure (Mt k r))
    (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (x x' : Ix S → B.Mat k r → (Wq →L[ℂ] Wp))
    (Φ Φ' : Ix S → RadSp k r D.z D.z' D.π D.π')
    (hx : ∀ a, ∀ (A : ℝ) (m : ℕ), B.InCC A m (x a)) (hx' : ∀ a, ∀ (A : ℝ) (m : ℕ), B.InCC A m (x' a))
    (hΦ : ∀ a, ∀ y ∈ DomR k r D.z D.z',
      (Φ a : Fn k r (Wq →L[ℂ] Wp)) y.1 y.2 = resG k r (Fin.last r) (B.JF D (x a)) y.1 y.2)
    (hΦ' : ∀ a, ∀ y ∈ DomR k r D.z D.z',
      (Φ' a : Fn k r (Wq →L[ℂ] Wp)) y.1 y.2 = resG k r (Fin.last r) (B.JF D (x' a)) y.1 y.2) (c : Fin r → ℂ) :
    Integrable (fun c' : Cf r 0 => ((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ∑ b, pairAt μ (Φ b) (Φ' b) (glue 0 c c')) := by sorry
