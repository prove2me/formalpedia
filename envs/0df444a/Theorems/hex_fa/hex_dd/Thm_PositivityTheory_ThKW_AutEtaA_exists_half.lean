-- Prove2me | Theorems.hex_fa.hex_dd.Thm_PositivityTheory_ThKW_AutEtaA_exists_half
-- name    : PositivityTheory.ThKW.AutEtaA.exists_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:30:30.45739+00:00
-- url     : https://prove2.me/theorems/fadd8bdd-a1b7-5a63-98c1-9c57f95698e8
-- title:
--   Aut Eta A: exists half
-- statement:
--   The Aut Eta A construction uses the exists half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaA.lean#L223-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaA.lean#L223-L248

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_64.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmQuadraticCharacterEqProdRealSigns
import Definitions.hex_b0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNorm
import Definitions.hex_61.hex_39.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_NormSum_VacInt_exists_half
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.AutEtaA.exists_half {σ : E →ₐ[F] E} (h : IsCMExt F E σ) :
    ∃ (θ : E) (d : 𝓞 F) (ε : AEF F E) (ι : Af F), (d : F) ≠ 0 ∧ σ θ = -θ ∧ θ * θ = algebraMap F E (d : F) ∧
      (∀ x : E, ∃ u w : F, x = u • (1 : E) + w • θ) ∧
      ε * ε = ε ∧ ε * cAF σ ε = 0 ∧ infPartF F E ε = 0 ∧ ε + cAF σ ε = algebraMap (AF F) (AEF F E) (pairA F 0 ι) ∧
      (∀ v, (evalV F v ι = 1 ∧ IsSquare (algebraMap F (Fv F v) (d : F))) ∨
        (evalV F v ι = 0 ∧ ¬ IsSquare (algebraMap F (Fv F v) (d : F)))) ∧
      ∀ e, IsSplitIdemF σ e → (ε * e = e ∧ ε * cAF σ e = 0) ∨ (ε * e = 0 ∧ ε * cAF σ e = cAF σ e) := by sorry
