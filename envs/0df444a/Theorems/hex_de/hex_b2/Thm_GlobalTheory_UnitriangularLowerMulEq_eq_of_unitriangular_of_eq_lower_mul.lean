-- Prove2me | Theorems.hex_de.hex_b2.Thm_GlobalTheory_UnitriangularLowerMulEq_eq_of_unitriangular_of_eq_lower_mul
-- name    : GlobalTheory.UnitriangularLowerMulEq.eq_of_unitriangular_of_eq_lower_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:43:30.615341+00:00
-- url     : https://prove2.me/theorems/deb2de16-7d1e-48c5-960f-71fb1487471f
-- title:
--   Unitriangular Lower Mul Eq: eq of unitriangular of eq lower mul
-- statement:
--   The Unitriangular Lower Mul Eq construction uses the eq of unitriangular of eq lower mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/EqOfUnitriangularOfEqLowerMul.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/EqOfUnitriangularOfEqLowerMul.lean#L7-L37

import Mathlib
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EqOfUnitriangularOfEqLowerMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitriangularLowerMulEq
open Matrix

theorem GlobalTheory.UnitriangularLowerMulEq.eq_of_unitriangular_of_eq_lower_mul {S : Type} [inst : CommRing S] {n : ℕ}
    (A A' L : Matrix (Fin n) (Fin n) S)
    (hA : ∀ (i j : Fin n), j < i → A i j = (0 : S)) (hA1 : ∀ (i : Fin n), A i i = (1 : S))
    (hA' : ∀ (i j : Fin n), j < i → A' i j = (0 : S)) (hA'1 : ∀ (i : Fin n), A' i i = (1 : S))
    (hL : ∀ (i j : Fin n), i < j → L i j = (0 : S)) (h : A' = L * A) : A' = A := by sorry
