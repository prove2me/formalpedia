-- Prove2me | Theorems.hex_ee.hex_35.Thm_GlobalTheory_T_exists_one_parameter_subgroup_maxCompact_skewHermitian
-- name    : GlobalTheory.T.exists_one_parameter_subgroup_maxCompact_skewHermitian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:18:15.730449+00:00
-- url     : https://prove2.me/theorems/ee35d273-e6cb-534c-b366-6b8fb5162d22
-- title:
--   T: exists one parameter subgroup max Compact skew Hermitian
-- statement:
--   The T construction uses the exists one parameter subgroup max Compact skew Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOneParameterSubgroupMaxCompactSkewHermitiaStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOneParameterSubgroupMaxCompactSkewHermitiaStatement.lean#L9-L13

import Mathlib
import Definitions.hex_c9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterSubgroupMaxCompactSkewHermitia
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterSubgroupMaxCompactSkewHermitiaStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_one_parameter_subgroup_maxCompact_skewHermitian : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (n : ℕ) (W : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (r s : ℕ), B.IsGood σ → W.IsSkew σ B r s →
    ∀ k ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W B.emb, ∃ γ ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Lines σ W, γ (Multiplicative.ofAdd (1 : ℝ)) = k ∧
      ∀ t, γ t ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W B.emb := by sorry
