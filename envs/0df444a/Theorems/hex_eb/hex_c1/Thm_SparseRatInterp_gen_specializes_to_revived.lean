-- Prove2me | Theorems.hex_eb.hex_c1.Thm_SparseRatInterp_gen_specializes_to_revived
-- name    : SparseRatInterp.gen_specializes_to_revived
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T13:36:54.733146+00:00
-- url     : https://prove2.me/theorems/ebc15ee0-484a-5214-8cdf-794a7f62d04d
-- title:
--   Specializing the six-seed generator recovers the revived polynomial
-- statement:
--   Consider the published six-variable generator, whose last two variables are $u,v$. Fix a coordinate $i$ and a list of distinct nodes $\gamma$. Substitute $v=\gamma_i$ and replace $u$ by the new indeterminate minus the old KS coordinate at $i$. The first four seed variables stay fixed. For every input polynomial $f$, the resulting polynomial over the four-variable seed ring is exactly the substitution by the published revived generator.
-- source:
--   Aminadav Chuyoon and Amir Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569, §2.3, pp. 9–10 (manuscript SHA-256 c9be10484adf5a7b62d07456410fa5c7904939be0f95e880afa64aed54659a1d). Equation (3), p. 10, formalized as an equality for every polynomial over the seed ring. The construction combines the Klivans–Spielman and Shpilka–Volkovich generators.

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem gen_specializes_to_revived {F : Type} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (hγ : Function.Injective γ)
    (i : Fin n) (f : MvPolynomial (Fin n) F) :
    let φ : Fin 6 → Polynomial (MvPolynomial (Fin 4) F) := fun j =>
      if hj : (j : ℕ) < 4 then Polynomial.C (X ⟨j.val, hj⟩)
      else if j = 4 then Polynomial.X - Polynomial.C (ksGen n m q α β i)
      else Polynomial.C (C (γ i))
    MvPolynomial.aeval φ (bind₁ (gen n m q α β γ) f) =
      MvPolynomial.aeval (revGen n m q α β i) f := by sorry

end SparseRatInterp
