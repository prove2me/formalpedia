-- Prove2me | Theorems.hex_fc.hex_50.Thm_HodgeComputer_FourPlusTwoResidual_denominator_free_numerators_of_rational_affine_twisted_current
-- name    : HodgeComputer.FourPlusTwoResidual.denominator_free_numerators_of_rational_affine_twisted_current
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T11:11:31.785051+00:00
-- url     : https://prove2.me/theorems/fc500a04-24d9-5672-857a-e45f694f7136
-- title:
--   Clear rational affine twisted current to polynomial numerators
-- statement:
--   **Claim.** Clearing a common denominator of a rational twisted current yields polynomial $N$ solving the denom-free identity.
--
--   **Donors:** math.AC fraction-field clearing; proved clearing patterns on the core side.

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.denominator_free_numerators_of_rational_affine_twisted_current
    (h : ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (_ : Algebra (MvPolynomial (Fin 3) ℂ) K)
      (_ : IsFractionRing (MvPolynomial (Fin 3) ℂ) K)
      (δ : Fin 3 → Derivation ℤ K K) (q : Fin 3 → K),
      (∀ (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ),
          δ i (algebraMap (MvPolynomial (Fin 3) ℂ) K p) =
            algebraMap (MvPolynomial (Fin 3) ℂ) K (MvPolynomial.pderiv i p)) ∧
        (2 : K) * (∑ i, q i * δ i (algebraMap (MvPolynomial (Fin 3) ℂ) K
              HodgeComputer.FourPlusTwoResidual.affineCore)) -
          (3 : K) * algebraMap (MvPolynomial (Fin 3) ℂ) K
              HodgeComputer.FourPlusTwoResidual.affineCore * (∑ i, δ i (q i)) =
          (3 : K) * algebraMap (MvPolynomial (Fin 3) ℂ) K (MvPolynomial.X 1 ^ 3)) :
    ∃ (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      2 * (∑ i, N i * MvPolynomial.pderiv i HodgeComputer.FourPlusTwoResidual.affineCore) -
          3 * HodgeComputer.FourPlusTwoResidual.affineCore * (∑ i, MvPolynomial.pderiv i (N i)) =
        3 * MvPolynomial.X 1 ^ 3 := by sorry
