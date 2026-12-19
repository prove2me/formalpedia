-- Prove2me | Theorems.hex_f5.hex_a3.Thm_cert246Data_stored_quadratic_margin
-- name    : cert246Data.stored_quadratic_margin
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:40:47.323892+00:00
-- url     : https://prove2.me/theorems/f5a37132-9742-5eef-b87e-a5d2f7e9cab2
-- title:
--   A strict 12-decimal enclosure for the stored dimension 50 quadratic ratio
-- statement:
--   Let $I,J$ denote the sums of the 138 and 172 signed stored rows, respectively. Then $I>0$, $4I<50J$, and $4.000000917784<50J/I<4.000000917785$. These are statements about the stored integers. Identification with the integrals is a separate step.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Witness.lean, certStoredInequality. Extended to an exact two-sided enclosure.

import Definitions.hex_c9.hex_d9.Def_PG246_StoredTotals
import Mathlib.Data.Fintype.Basic
open PrimeGaps.Gap246

theorem cert246Data.stored_quadratic_margin :
    let I := ∑ row : Fin 138, certLhsStoredRow row
    let J := ∑ row : Fin 172, certRhsStoredRow row
    0 < I ∧ 4 * I < 50 * J ∧
    4000000917784 * I < 10^12 * (50 * J) ∧
    10^12 * (50 * J) < 4000000917785 * I := by sorry
