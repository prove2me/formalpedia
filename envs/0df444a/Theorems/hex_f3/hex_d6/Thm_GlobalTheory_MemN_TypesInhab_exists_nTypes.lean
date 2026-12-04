-- Prove2me | Theorems.hex_f3.hex_d6.Thm_GlobalTheory_MemN_TypesInhab_exists_nTypes
-- name    : GlobalTheory.MemN.TypesInhab.exists_nTypes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:28.512351+00:00
-- url     : https://prove2.me/theorems/f3d63dd6-c82c-56a0-8b53-f1b7b334b0ae
-- title:
--   Types Inhab: exists n Types
-- statement:
--   The Types Inhab construction uses the exists n Types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L329-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L329-L348

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab

theorem GlobalTheory.MemN.TypesInhab.exists_nTypes : ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (χ : Chi B.toPre)
    (nd : NData B.R B.host W.what₂) (A : NAut nd), IsEmpty nd.Loc → HasChi nd χ →
    (∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p) →
    (∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p) →
    (GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0)) →
    ∃ T : NTypes A, T.IdempotentMatchesAction ∧ ∀ x, ∃ y : ↥B.LL0, B.embLL (y : B.LL) = T.e0.coeff x := by sorry
