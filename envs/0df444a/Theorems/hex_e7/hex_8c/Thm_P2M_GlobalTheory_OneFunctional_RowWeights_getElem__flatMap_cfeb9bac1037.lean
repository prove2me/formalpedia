-- Prove2me | Theorems.hex_e7.hex_8c.Thm_P2M_GlobalTheory_OneFunctional_RowWeights_getElem__flatMap_cfeb9bac1037
-- name    : P2M_GlobalTheory_OneFunctional_RowWeights_getElem__flatMap_cfeb9bac1037
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:58.721674+00:00
-- url     : https://prove2.me/theorems/e78c4a1f-ffb6-5fb5-8f4f-ce8a346186bf
-- title:
--   P2 M Global Theory One Functional Row Weights get Elem  flat Map cfeb9bac1037: P2 M Global Theory One Functional Row Weights get Elem  flat Map cfeb9bac1037
-- statement:
--   The P2 M Global Theory One Functional Row Weights get Elem  flat Map cfeb9bac1037 construction uses the P2 M Global Theory One Functional Row Weights get Elem  flat Map cfeb9bac1037 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L152-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L152-L163

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.RowWeights
variable {S : Sizes}

theorem P2M_GlobalTheory_OneFunctional_RowWeights_getElem__flatMap_cfeb9bac1037 {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ a, (f a).length = n) (L : List α) (j r : ℕ)
    (hj : j < L.length) (hr : r < n) : (L.flatMap f)[j * n + r]? = (f L[j])[r]? := by sorry

alias «GlobalTheory».«OneFunctional».«RowWeights».«getElem?_flatMap» := P2M_GlobalTheory_OneFunctional_RowWeights_getElem__flatMap_cfeb9bac1037
