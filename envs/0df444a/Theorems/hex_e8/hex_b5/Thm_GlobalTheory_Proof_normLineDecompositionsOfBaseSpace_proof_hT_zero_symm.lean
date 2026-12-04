-- Prove2me | Theorems.hex_e8.hex_b5.Thm_GlobalTheory_Proof_normLineDecompositionsOfBaseSpace_proof_hT_zero_symm
-- name    : GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.hT_zero_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:40:37.066673+00:00
-- url     : https://prove2.me/theorems/e8b5b635-3002-5160-8712-0ef1e93bf478
-- title:
--   norm Line Decompositions Of Base Space proof: h T zero symm
-- statement:
--   The norm Line Decompositions Of Base Space proof construction uses the h T zero symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean#L21-L23

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_07.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents

theorem GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.hT_zero_symm {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) {x y : S.V}
    (h : S.hT x y = 0) : S.hT y x = 0 := by sorry
