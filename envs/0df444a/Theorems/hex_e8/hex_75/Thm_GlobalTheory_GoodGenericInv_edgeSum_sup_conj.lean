-- Prove2me | Theorems.hex_e8.hex_75.Thm_GlobalTheory_GoodGenericInv_edgeSum_sup_conj
-- name    : GlobalTheory.GoodGenericInv.edgeSum_sup_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:56:01.468485+00:00
-- url     : https://prove2.me/theorems/e875ad4d-41fe-5477-8127-aa2a327c8387
-- title:
--   Good Generic Inv: edge Sum sup conj
-- statement:
--   The Good Generic Inv construction uses the edge Sum sup conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericLevelCharacterAlternatingSignConjInv.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericLevelCharacterAlternatingSignConjInv.lean#L56-L69

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericLevelCharacterAlternatingSignConjInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField Matrix Formalism.DivisionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodGenericInv
variable {κ : Type} [CommRing κ] {r : ℕ}

theorem GlobalTheory.GoodGenericInv.edgeSum_sup_conj (u : GL (Fin r) κ) :
    edgeSum supEdge (sgnDiag κ r * u * (sgnDiag κ r)⁻¹) = - edgeSum supEdge u := by sorry
