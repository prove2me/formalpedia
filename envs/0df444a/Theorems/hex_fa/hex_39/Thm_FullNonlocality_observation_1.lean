-- Prove2me | Theorems.hex_fa.hex_39.Thm_FullNonlocality_observation_1
-- name    : FullNonlocality.observation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:41:30.204611+00:00
-- url     : https://prove2.me/theorems/fa39babc-bf67-5188-bd87-f7c05299c22e
-- title:
--   Observation 1 — a family is antidistinguishable iff it has an antidistinguishing measurement with any number of outcomes
-- statement:
--   Let $\{\rho_j\}_{j\in[n]}$ be positive semidefinite operators on $\mathbb C^\iota$ (in particular, states). Then $\{\rho_j\}_{j\in[n]}$ is antidistinguishable — there is a POVM $\{M_j\}_{j\in[n]}$ with $\operatorname{Tr}[M_j\rho_j]=0$ for all $j$ — if and only if there exist $k\in\mathbb N$ and a POVM $\{M_{j'}\}_{j'\in[k]}$ such that for every $j'$ there is $j$ with $\operatorname{Tr}[M_{j'}\rho_j]=0$ (Eq. (A1)), i.e. an antidistinguishing measurement.
--
--   Differences from the source:
--   - generalization: "a set of states {ρ_j}" → any finite family of positive semidefinite matrices; reason: the proof never uses the unit trace; states are positive semidefinite, so the statement specializes to the paper's
--   - encoding: the set {ρ_j}_{j∈[n]} and measurement {M_j}_{j∈[k]} → indexed families Fin n → Matrix, Fin k → Matrix; reason: Lean convention; a repeated member changes neither side
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Observation 1, p. 10

import Mathlib
import Definitions.hex_0b.hex_da.Def_FullNonlocality_Antidistinguishable

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace FullNonlocality

/-- Observation 1 (arXiv:2604.26605v1, App. A, p. 10): a family `{ρ_j}_{j ∈ [n]}` is
antidistinguishable iff there is a measurement `{M_j}_{j ∈ [k]}` (any number `k` of outcomes)
each of whose elements annihilates some `ρ_j` (Eq. (A1)). Stated for positive semidefinite
families, which include states. -/
theorem observation_1 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ρ : Fin n → Matrix ι ι ℂ) (hρ : ∀ j, (ρ j).PosSemidef) :
    IsAntidistinguishable ρ ↔
      ∃ (k : ℕ) (M : Fin k → Matrix ι ι ℂ), IsPOVM M ∧ ∀ j', ∃ j, (M j' * ρ j).trace = 0 := by sorry

end FullNonlocality
