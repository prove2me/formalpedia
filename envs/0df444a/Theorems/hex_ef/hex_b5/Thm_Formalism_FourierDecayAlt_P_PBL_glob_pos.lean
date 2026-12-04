-- Prove2me | Theorems.hex_ef.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBL_glob_pos
-- name    : Formalism.FourierDecayAlt.P.PBL.glob_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:56:29.349676+00:00
-- url     : https://prove2.me/theorems/efb5f3cc-31be-5b54-afba-989fa3ed8ee9
-- title:
--   PBL: glob pos
-- statement:
--   The PBL construction uses the glob pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveLocalBuiltPlaces.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveLocalBuiltPlaces.lean#L51-L53

import Definitions.hex_d3.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockKWave
import Definitions.hex_82.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalBuiltPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}

theorem Formalism.FourierDecayAlt.P.PBL.glob_pos (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) : 0 < S.G.g ∧ 0 < S.G.ka := by sorry
