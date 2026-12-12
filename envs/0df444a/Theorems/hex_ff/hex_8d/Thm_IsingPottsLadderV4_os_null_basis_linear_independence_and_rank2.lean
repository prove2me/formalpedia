-- Prove2me | Theorems.hex_ff.hex_8d.Thm_IsingPottsLadderV4_os_null_basis_linear_independence_and_rank2
-- name    : IsingPottsLadderV4.os_null_basis_linear_independence_and_rank2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:24.137131+00:00
-- url     : https://prove2.me/theorems/ff8ddb7a-734e-5ec7-9d6c-930ae041bed2
-- title:
--   Os null basis linear independence and rank2: Theorem 2d (Linear Independence of All `2*(M-1)` OS Null Vectors & Rank-2 Boundary Surjectivity)
-- statement:
--   Theorem 2d (Linear Independence of All `2*(M-1)` OS Null Vectors & Rank-2 Boundary Surjectivity).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.os_null_basis_linear_independence_and_rank2` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L492-L569

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.os_null_basis_linear_independence_and_rank2
    (Wplus : Bool → Nat → Int) (M : Nat) (hM : 1 ≤ M)
    (hwF : Wplus false 0 ≠ 0) (hwT : Wplus true 0 ≠ 0) :
    (∀ (c : Bool → Nat → Int),
      (∀ s i, i < M →
        sumFin (fun k => if 1 ≤ k then c false k * osNullVec Wplus false k s i +
                                        c true k * osNullVec Wplus true k s i else 0) M = 0) →
      ∀ s k, 1 ≤ k → k < M → c s k = 0) ∧
    (osBoundaryProj Wplus (fun s i => if s = false ∧ i = 0 then 1 else 0) M false = Wplus false 0 ∧
     osBoundaryProj Wplus (fun s i => if s = false ∧ i = 0 then 1 else 0) M true = 0 ∧
     osBoundaryProj Wplus (fun s i => if s = true ∧ i = 0 then 1 else 0) M false = 0 ∧
     osBoundaryProj Wplus (fun s i => if s = true ∧ i = 0 then 1 else 0) M true = Wplus true 0) := by sorry
