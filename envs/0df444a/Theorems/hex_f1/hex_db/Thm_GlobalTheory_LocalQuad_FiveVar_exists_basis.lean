-- Prove2me | Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
-- name    : GlobalTheory.LocalQuad.FiveVar.exists_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T16:01:50.426805+00:00
-- url     : https://prove2.me/theorems/f1db58d8-a0b5-449e-a9e5-667bffbf071c
-- title:
--   Five Var: exists basis
-- statement:
--   The Five Var construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsZeroFiveOfValuation.lean#L134-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsZeroFiveOfValuation.lean#L134-L191

import Mathlib
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsZeroFiveOfValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix WithZero
open GlobalTheory GlobalTheory.LocalQuad
open GlobalTheory.LocalQuad.FiveVar
variable {K : Type*} [Field K] {n : Type*} [Fintype n]
variable [DecidableEq n]

theorem GlobalTheory.LocalQuad.FiveVar.exists_basis (h2 : (2 : K) ≠ 0) (v : Valuation K ℤᵐ⁰)
    (hsq : ∀ x : K, v (x - 1) < v 4 → IsSquare x) (a : n → K)
    (han : ∀ x, qf a x = 0 → x = 0) :
    ∃ P : Matrix n n K, (∀ j, qf a (P j) ≠ 0) ∧
      ∀ (c : n → K) (j : n), v (c j) ^ 2 * v (qf a (P j)) ≤ v (qf a (∑ k, c k • P k)) := by sorry
