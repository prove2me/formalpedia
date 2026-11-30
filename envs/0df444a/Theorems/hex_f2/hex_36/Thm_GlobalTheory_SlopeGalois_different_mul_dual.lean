-- Prove2me | Theorems.hex_f2.hex_36.Thm_GlobalTheory_SlopeGalois_different_mul_dual
-- name    : GlobalTheory.SlopeGalois.different_mul_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:59:38.27767+00:00
-- url     : https://prove2.me/theorems/f236c670-a933-53c9-a2df-eb95b59c41d4
-- title:
--   Slope Galois: different mul dual
-- statement:
--   The Slope Galois construction uses the different mul dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfGaloisStable.lean#L68-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfGaloisStable.lean#L68-L87

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeGalois

theorem GlobalTheory.SlopeGalois.different_mul_dual {K : Type} [Field K] [NumberField K] [DecidableEq (Free.ChooseBasisIndex ℤ (𝓞 K))]
    {δ : 𝓞 K} (hδ : δ ∈ differentIdeal ℤ (𝓞 K)) (r : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∃ α : 𝓞 K, (α : K) =
      δ * (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K) r := by sorry
