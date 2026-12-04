-- Prove2me | Theorems.hex_f2.hex_a6.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_weight_product_germ_indep
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.weight_product_germ_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:29.109781+00:00
-- url     : https://prove2.me/theorems/f2a6f2ea-4a5f-530b-a811-0eb6c8d93b9f
-- title:
--   Form Norm Sum Identities: weight product germ indep
-- statement:
--   The Form Norm Sum Identities construction uses the weight product germ indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L37-L45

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

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.weight_product_germ_indep (k r : ℕ) (GG GG' : ℝ) (fr : ℕ → ℕ → ℝ) :
    ∀ (b : ℕ) (P : C.LPt), b + D.ptSize P ≤ r + 1 → C.nAux k r GG fr b P = C.nAux k r GG' fr b P
  := by sorry
