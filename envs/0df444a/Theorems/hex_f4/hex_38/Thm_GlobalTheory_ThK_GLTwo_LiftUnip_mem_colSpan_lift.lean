-- Prove2me | Theorems.hex_f4.hex_38.Thm_GlobalTheory_ThK_GLTwo_LiftUnip_mem_colSpan_lift
-- name    : GlobalTheory.ThK.GLTwo.LiftUnip.mem_colSpan_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:33:34.790725+00:00
-- url     : https://prove2.me/theorems/f438ac45-e2bf-53a1-9fd2-182b67c874d4
-- title:
--   Lift Unip: mem col Span lift
-- statement:
--   The Lift Unip construction uses the mem col Span lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneFourierExpansion.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneFourierExpansion.lean#L70-L87

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_55.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneFourierExpansion
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GLTwo GlobalTheory.ThK.GLTwo.LiftUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.StdPar
open GlobalTheory.SiegelSet (adMat)
omit [NumberField E]

theorem GlobalTheory.ThK.GLTwo.LiftUnip.mem_colSpan_lift {n n₁ r : ℕ} {X' : Matrix (Fin n) (Fin (r + 1)) E} {Xf : Matrix (Fin n₁) (Fin r) E}
    {x : Fin n → E} {ι : Matrix (Fin n) (Fin n₁) E} (h0 : ∀ k, X' k 0 = x k)
    (hs : ∀ k (i : Fin r), X' k i.succ = (ι * Xf) k i) (I : Set (Fin r)) (w : Fin n → AE F E) :
    w ∈ colSpan F X' (insert 0 (Fin.succ '' I)) ↔
      ∃ (c : AE F E) (z : Fin n₁ → AE F E), z ∈ colSpan F Xf I ∧ w = c • incV F x + incM F ι *ᵥ z := by sorry
