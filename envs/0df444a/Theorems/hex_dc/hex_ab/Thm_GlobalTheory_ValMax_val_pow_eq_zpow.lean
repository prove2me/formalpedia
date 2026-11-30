-- Prove2me | Theorems.hex_dc.hex_ab.Thm_GlobalTheory_ValMax_val_pow_eq_zpow
-- name    : GlobalTheory.ValMax.val_pow_eq_zpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:06:03.752661+00:00
-- url     : https://prove2.me/theorems/dcab8ce0-0025-5047-afd3-bb7ff04ffd53
-- title:
--   Val Max: val pow eq zpow
-- statement:
--   The Val Max construction uses the val pow eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatDegreeMinpolyLe.lean#L85-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatDegreeMinpolyLe.lean#L85-L130

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatDegreeMinpolyLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ValMax
variable {Ω : Type} [Field Ω]
variable [Algebra ℚ Ω]

theorem GlobalTheory.ValMax.val_pow_eq_zpow (V : ValuationSubring Ω) {q : ℕ} (hq : q.Prime)
    (hV : V.valuation (q : Ω) < 1) {x : Ω} (hx : x ≠ 0) (hi : IsIntegral ℚ x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (minpoly ℚ x).natDegree ∧
      ∃ e : ℤ, V.valuation x ^ k = V.valuation (q : Ω) ^ e := by sorry
