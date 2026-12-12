-- Prove2me | Theorems.hex_e8.hex_a4.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_hamming_low_r_higher_rank_all_t
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_low_r_higher_rank_all_t
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:15:31.216351+00:00
-- url     : https://prove2.me/theorems/e8a4903b-fde0-59e6-a0af-16aef5df7629
-- title:
--   Hamming low r higher rank all t: Theorem 16: Exact universal algebraic higher-rank feasibility for binary Hamming `H(2j, 2)` and
-- statement:
--   Theorem 16: Exact universal algebraic higher-rank feasibility for binary Hamming `H(2j, 2)` and
--       `H(2j+1, 2)` at `r = 3, 4` for ALL `t : Nat` (`j = r + t`), with exact polynomial degree `r`
--       certified directly inside the Lean 4.36.0 kernel (zero interpolation).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_low_r_higher_rank_all_t` from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2571-L2613

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_low_r_higher_rank_all_t :
    ((hammingEvenDiffPoly 3).length = 4 ∧ (hammingEvenDiffPoly 4).length = 5 ∧
     (hammingOddDiffPoly 3).length = 4 ∧ (hammingOddDiffPoly 4).length = 5) ∧
    (∀ r ∈ ([3, 4] : List Nat), ∀ t : Nat,
      let j := r + t
      (2 * (j : Int) + 2) * (binomNat (2 * j) r : Int) <
        (powNat 2 r : Int) *
          ((binomNat (j - 1) r : Int) * (j : Int) + (binomNat j r : Int) * ((j : Int) + 1) +
           (binomNat (2 * j) r : Int)) ∧
      (2 * (j : Int) + 2) * (binomNat (2 * j + 1) r : Int) <
        (powNat 2 r : Int) *
          ((binomNat j r : Int) * (2 * (j : Int) + 1) + (binomNat (2 * j + 1) r : Int))) := by sorry
