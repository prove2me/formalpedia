-- Prove2me | Theorems.hex_f7.hex_98.Thm_Formalism_FourierDecayAlt_P_PBI_fco_gram
-- name    : Formalism.FourierDecayAlt.P.PBI.fco_gram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:57:05.412096+00:00
-- url     : https://prove2.me/theorems/f798fca3-6bd1-5b4a-b57f-cd23497898cf
-- title:
--   PBI: fco gram
-- statement:
--   The PBI construction uses the fco gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean#L15-L27

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)

theorem Formalism.FourierDecayAlt.P.PBI.fco_gram (hT : 0 < T) (hT' : 0 < T') (a a' : Fin (r + 1)) :
    hco T' (fco T T' a) (fco T T' a') = if a = Fin.last r ∧ a' = Fin.last r then -((T : ℝ) : ℂ) else 0 := by sorry
