-- Prove2me | Theorems.hex_f8.hex_e0.Thm_GlobalTheory_ChowHt_Associativity_localLength_eq_colon_add_sup
-- name    : GlobalTheory.ChowHt.Associativity.localLength_eq_colon_add_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:20.685481+00:00
-- url     : https://prove2.me/theorems/f8e09d32-0e6e-4541-bb05-d54f5d59e056
-- title:
--   Associativity: local Length eq colon add sup
-- statement:
--   The Associativity construction uses the local Length eq colon add sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L103-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L103-L114

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]

theorem GlobalTheory.ChowHt.Associativity.localLength_eq_colon_add_sup (I Q : Ideal R) [Q.IsPrime] (f : R) :
    localLength I Q = localLength (Submodule.colon I {f}) Q +
      localLength (I ⊔ Ideal.span {f}) Q := by sorry
