-- Prove2me | Theorems.hex_e0.hex_43.Thm_P2M_GlobalTheory_torsionFree_of_finite_domain_action__36389dbe9429
-- name    : P2M_GlobalTheory_torsionFree_of_finite_domain_action__36389dbe9429
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:19.994209+00:00
-- url     : https://prove2.me/theorems/e043bddc-82bc-4d7f-89c8-0224ef8e4509
-- title:
--   P2 M Global Theory torsion Free of finite domain action  36389dbe9429: P2 M Global Theory torsion Free of finite domain action  36389dbe9429
-- statement:
--   The P2 M Global Theory torsion Free of finite domain action  36389dbe9429 construction uses the P2 M Global Theory torsion Free of finite domain action  36389dbe9429 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulRepMulVecInjective.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulRepMulVecInjective.lean#L27-L29

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulRepMulVecInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem P2M_GlobalTheory_torsionFree_of_finite_domain_action__36389dbe9429 :
    ∀ (R Λ : Type) [CommRing R] [IsDomain R] [CommRing Λ] [IsDomain Λ] [Algebra R Λ] [Module.Finite R Λ] [FaithfulSMul R Λ] (h : ℕ) (ρ : Λ →ₐ[R] Matrix (Fin h) (Fin h) R) (a : Λ) (x : Fin h → R), a ≠ 0 → (ρ a).mulVec x = 0 → x = 0 := by sorry

alias «GlobalTheory».«torsionFree_of_finite_domain_action'» := P2M_GlobalTheory_torsionFree_of_finite_domain_action__36389dbe9429
