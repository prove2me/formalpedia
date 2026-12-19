-- Prove2me | Theorems.hex_e6.hex_bf.Thm_cert246Data_quadratic_forms_exact
-- name    : cert246Data.quadratic_forms_exact
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:44:30.434776+00:00
-- url     : https://prove2.me/theorems/e6bf5d45-a763-53c0-b80d-e5345a953f81
-- title:
--   Both integer quadratic forms equal the scaled rational pairings in dimension 50
-- statement:
--   For the 1,295 labels of the explicit polynomial at $\varepsilon=1/25$, the two full integer double sums are exactly $D I$ and $D J$ over the rationals, where $D=25^{101}\,101!\,(26!)^2$ and $I,J$ are the coefficient-weighted norm and one-coordinate marginal pairings. No identification of stored row sums is assumed.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Certificate/{MomentSound,Fast}.lean and Moments/BoundAssembly.lean. Specialization to the verified table and extraction of both full identities.

import Definitions.hex_62.hex_a3.Def_PG246_QuadraticForms
import Theorems.hex_cf.hex_d4.Thm_cert246Data_factorial_moment_pairs_50
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.quadratic_forms_exact :
    let C := preEpsWitnessInt
    (∑ i, ∑ j, (C.lhsPairTerm i j : ℚ)) =
      (epsDenom 50 (25 : ℕ) 25 : ℚ) *
      ∑ i, ∑ j, (C.coeff i : ℚ) * C.coeff j *
        IEpsExplicit 50 (1 / (25 : ℕ)) (C.a i)
          (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
          (C.sig (C.sigIndex j) : Multiset ℕ) ∧
    (∑ i, ∑ j, (C.rhsPairTerm i j : ℚ)) =
      (epsDenom 50 (25 : ℕ) 25 : ℚ) *
      ∑ i, ∑ j, (C.coeff i : ℚ) * C.coeff j *
        JEpsExplicit 50 (1 / (25 : ℕ)) (C.a i)
          (C.sig (C.sigIndex i) : Multiset ℕ) (C.a j)
          (C.sig (C.sigIndex j) : Multiset ℕ) := by sorry
