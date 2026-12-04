-- Prove2me | Theorems.hex_fa.hex_5d.Thm_GlobalTheory_Mem_GaloisStage_exists_nStage_of_rows
-- name    : GlobalTheory.Mem.GaloisStage.exists_nStage_of_rows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:56:43.305237+00:00
-- url     : https://prove2.me/theorems/fa5d5d53-568b-5d00-9398-0ae1360193b9
-- title:
--   Galois Stage: exists n Stage of rows
-- statement:
--   The Galois Stage construction uses the exists n Stage of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTupleConditionOfIdempotentZero.lean#L921-L960
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTupleConditionOfIdempotentZero.lean#L921-L960

import Mathlib
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_42.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingHomOfIsIntegral
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GaloisStage
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open scoped Pointwise
variable {R : Ranks}

theorem GlobalTheory.Mem.GaloisStage.exists_nStage_of_rows (B : Base) (C : Cols B) (W : RowsRest B C) (L : LocStage)
    (hsha : ∀ p e, W.shaLen p e = shaTrue B.host p e) (heta : ∀ j w, 1 ≤ j → j ≤ B.R.m → W.etaJ j w = 0)
    (hOp : ∀ μ, W.eOp μ = 0) (hMt : ∀ μ j, W.eMt μ j = 0) :
    ∃ N : NStage B C W, N.toLocStage = L := by sorry
