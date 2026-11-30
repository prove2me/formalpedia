-- Prove2me | Theorems.hex_e9.hex_58.Thm_P2M_GlobalTheory_PrAcyc_d__succ_4856d47cdbe5
-- name    : P2M_GlobalTheory_PrAcyc_d__succ_4856d47cdbe5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:16.036375+00:00
-- url     : https://prove2.me/theorems/e9587e88-2742-5427-b2dc-980acef21c74
-- title:
--   P2 M Global Theory Pr Acyc d  succ 4856d47cdbe5: P2 M Global Theory Pr Acyc d  succ 4856d47cdbe5
-- statement:
--   The P2 M Global Theory Pr Acyc d  succ 4856d47cdbe5 construction uses the P2 M Global Theory Pr Acyc d  succ 4856d47cdbe5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L61-L65

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.PrAcyc

theorem P2M_GlobalTheory_PrAcyc_d__succ_4856d47cdbe5 {N p r : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk (r + 1) ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨p, r + 1, a, b⟩ : Pr N) =
      ∑ j : Fin (r + 2), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (⟨p, r, a, SimplexCategory.δ j ≫ b⟩ : Pr N) 1 := by sorry

alias «GlobalTheory».«PrAcyc».«d₂_succ» := P2M_GlobalTheory_PrAcyc_d__succ_4856d47cdbe5
