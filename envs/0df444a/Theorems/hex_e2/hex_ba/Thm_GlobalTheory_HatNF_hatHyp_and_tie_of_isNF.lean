-- Prove2me | Theorems.hex_e2.hex_ba.Thm_GlobalTheory_HatNF_hatHyp_and_tie_of_isNF
-- name    : GlobalTheory.HatNF.hatHyp_and_tie_of_isNF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:56.742462+00:00
-- url     : https://prove2.me/theorems/e2ba29fb-77b7-5967-970f-b2cc1abc9827
-- title:
--   Hat NF: hat Hyp and tie of is NF
-- statement:
--   The Hat NF construction uses the hat Hyp and tie of is NF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalFormActualOperatorsAlgebraicHypotheses.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalFormActualOperatorsAlgebraicHypotheses.lean#L41-L73

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_36.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF

theorem GlobalTheory.HatNF.hatHyp_and_tie_of_isNF :
    ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
      [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
      (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r)
      (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)),
      P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → HatHyp d ∧ Comparison₂ d L st (M.sgn P l0) := by sorry
