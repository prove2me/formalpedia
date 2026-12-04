-- Prove2me | Theorems.hex_ec.hex_c1.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_lambdaValue_append_two
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.lambdaValue_append_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:19:19.077734+00:00
-- url     : https://prove2.me/theorems/ecc1fa30-727e-5519-8409-112b06ef2e1a
-- title:
--   Form Norm Sum Identities: lambda Value append two
-- statement:
--   The Form Norm Sum Identities construction uses the lambda Value append two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L201-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L201-L222

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.lambdaValue_append_two (S : C.HidaSetting E Wp Wq) (v : Fin S.f) (a : List C.Letter) (b0 m : ℕ) (hi : b0 + m + 2 ≤ S.G.r)
    (h : C.LPt) (hh : D.ptSize h = b0) (t c : ℂ) :
    lamP S v a (b0 + m + 2) (h ++ [(m + 1, t), (1, c)]) =
      √(C.nAux S.G.k S.G.r 0 S.fr 1 h) /
          (D.bSt (D.kapG (S.g : ℝ) (S6.rd E)) h *
            √(D.GamLev S.G.k S.G.r (D.kapG (S.g : ℝ) (S6.rd E)) (D.deG (S.g : ℝ) (S6.rd E)) (b0 + m + 2) *
              S.sizeAt v a)) *
        ((S.fr (1 + b0) (m + 1) * ‖t‖) ^ (((m + 1 : ℕ) : ℤ) * (C.Mlev S.G.k S.G.r (1 + b0 + (m + 1) - 1) + ((m + 1 : ℕ) : ℤ) - 3)) *
          (S.fr (1 + b0 + (m + 1)) 1 * ‖c‖) ^ (((1 : ℕ) : ℤ) * (C.Mlev S.G.k S.G.r (1 + b0 + (m + 1) + 1 - 1) + ((1 : ℕ) : ℤ) - 3)) /
          (betaZ (D.kapG (S.g : ℝ) (S6.rd E)) ((m + 1 : ℕ) : ℤ) * betaZ (D.kapG (S.g : ℝ) (S6.rd E)) ((1 : ℕ) : ℤ))) := by sorry
