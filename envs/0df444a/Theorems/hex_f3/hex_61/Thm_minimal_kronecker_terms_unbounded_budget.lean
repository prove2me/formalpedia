-- Prove2me | Theorems.hex_f3.hex_61.Thm_minimal_kronecker_terms_unbounded_budget
-- name    : minimal_kronecker_terms_unbounded_budget
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:19:37.908881+00:00
-- url     : https://prove2.me/theorems/f3617a42-a9af-5ac1-aac2-d038bac3e823
-- title:
--   Minimizing Kronecker term count can increase the sum of inner ranks by an unbounded factor
-- statement:
--   For a binary tensor whose first factor is a row, there is a three-term decomposition of inner rank cost 3 for which every minimum two-term decomposition costs 4. For the family indexed by nonzero k-bit rows, minimizing the number of terms reduces it from 2^k−1 to k and imposes cost exactly k·2^(k−1); the cost ratio is unbounded.
-- source:
--   Formalized research result, inventory entry P06-06.

import Definitions.hex_58.hex_d3.Def_B66P0606
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open KroneckerBudget Matrix

theorem minimal_kronecker_terms_unbounded_budget : KroneckerBudget.assembles KroneckerBudget.small KroneckerBudget.smallU KroneckerBudget.smallW ∧ KroneckerBudget.budget KroneckerBudget.smallU KroneckerBudget.smallW=3 ∧ (∃ (u : Fin 2 → KroneckerBudget.V 2) (v : Fin 2 → KroneckerBudget.Mat (Fin 2)), KroneckerBudget.assembles KroneckerBudget.small u v) ∧ (∀ (J : Type) [Fintype J] (u : J → KroneckerBudget.V 2) (v : J → KroneckerBudget.Mat (Fin 2)), KroneckerBudget.assembles KroneckerBudget.small u v → 2≤Fintype.card J ∧ (Fintype.card J=2 → KroneckerBudget.budget u v=4)) ∧ (∀ k, 0<k → Fintype.card (KroneckerBudget.NZ k)=2^k-1 ∧ KroneckerBudget.assembles (KroneckerBudget.diagMap k) (fun a : KroneckerBudget.NZ k => a.1) (KroneckerBudget.units k) ∧ KroneckerBudget.budget (fun a : KroneckerBudget.NZ k => a.1) (KroneckerBudget.units k)=2^k-1 ∧ (∃ (u : Fin k → KroneckerBudget.V k) (v : Fin k → KroneckerBudget.Mat (KroneckerBudget.NZ k)), KroneckerBudget.assembles (KroneckerBudget.diagMap k) u v) ∧ (∀ (J : Type) [Fintype J] (u : J → KroneckerBudget.V k) (v : J → KroneckerBudget.Mat (KroneckerBudget.NZ k)), KroneckerBudget.assembles (KroneckerBudget.diagMap k) u v → k≤Fintype.card J ∧ (Fintype.card J=k → KroneckerBudget.budget u v=k*2^(k-1)))) ∧ (∀ M : ℕ, ∃ k>0, M*(2^k-1)<k*2^(k-1)) := by sorry
