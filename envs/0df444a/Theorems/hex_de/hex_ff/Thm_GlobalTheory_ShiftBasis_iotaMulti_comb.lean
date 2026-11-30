-- Prove2me | Theorems.hex_de.hex_ff.Thm_GlobalTheory_ShiftBasis_iotaMulti_comb
-- name    : GlobalTheory.ShiftBasis.iotaMulti_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:21.799807+00:00
-- url     : https://prove2.me/theorems/deffdaec-9c72-4078-85b7-6a83ede27a02
-- title:
--   Shift Basis: iota Multi comb
-- statement:
--   The Shift Basis construction uses the iota Multi comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantProductOrders.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantProductOrders.lean#L33-L56

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ShiftBasis
variable (C : Type) [Field C]

theorem GlobalTheory.ShiftBasis.iotaMulti_comb {M : Type} [AddCommGroup M] [Module C M] (N : ℕ) (x : Fin N → M)
    (c : Matrix (Fin N) (Fin N) C) :
    exteriorPower.ιMulti C N (fun i => ∑ j, c i j • x j) = c.det • exteriorPower.ιMulti C N x := by sorry
