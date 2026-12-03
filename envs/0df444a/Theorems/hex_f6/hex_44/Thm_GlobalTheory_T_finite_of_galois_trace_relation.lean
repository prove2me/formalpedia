-- Prove2me | Theorems.hex_f6.hex_44.Thm_GlobalTheory_T_finite_of_galois_trace_relation
-- name    : GlobalTheory.T.finite_of_galois_trace_relation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:59:11.10642+00:00
-- url     : https://prove2.me/theorems/f6443c28-fb08-5fb0-a697-12ad56978541
-- title:
--   T: finite of galois trace relation
-- statement:
--   The T construction uses the finite of galois trace relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfGaloisTraceRelationStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfGaloisTraceRelationStatement.lean#L8-L14

import Mathlib
import Definitions.hex_99.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfGaloisTraceRelation
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfGaloisTraceRelationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_of_galois_trace_relation : ∀ (A R C : Type) [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing R] [CommRing C] [Algebra R C]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (act : G →* (C ≃ₐ[R] C)) (T : C →ₗ[R] R),
    (∀ c, algebraMap R C (T c) = ∑ g, act g c) →
    ∀ (a : A), a ≠ 0 → ∀ (n : ℕ) (x y : Fin n → C),
      (∀ g, ∑ i, x i * act g (y i) = if g = 1 then algebraMap R C (algebraMap A R a) else 0) →
    GlobalTheory.GoodEtale.TorsionFreeOver A R C → Module.Finite R C := by sorry
