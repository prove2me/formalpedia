-- Prove2me | Theorems.hex_f3.hex_32.Thm_QEC_Coding_BDL26ReplacementEmbedding_rxLocalFaceInclude_injective
-- name    : QEC.Coding.BDL26ReplacementEmbedding.rxLocalFaceInclude_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:44:09.687845+00:00
-- url     : https://prove2.me/theorems/f33262c8-fa5a-4b77-9d7c-4ddc9780870d
-- title:
--   BDL26 Replacement Embedding: rx Local Face Include injective
-- statement:
--   The BDL26 Replacement Embedding construction uses the rx Local Face Include injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L3734-L3737
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L3734-L3737

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.rxLocalFaceInclude_injective (P : TannerSquarePresentation) (S : OddScale) (x : P.X) :
    Function.Injective (rxLocalFaceInclude P S x) := by sorry
