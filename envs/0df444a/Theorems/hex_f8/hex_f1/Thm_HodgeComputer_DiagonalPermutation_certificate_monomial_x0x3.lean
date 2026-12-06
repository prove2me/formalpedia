-- Prove2me | Theorems.hex_f8.hex_f1.Thm_HodgeComputer_DiagonalPermutation_certificate_monomial_x0x3
-- name    : HodgeComputer.DiagonalPermutation.certificate_monomial_x0x3
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T18:33:18.571167+00:00
-- url     : https://prove2.me/theorems/f8f1a0e7-6f1c-5bc9-88b2-5519ac40d7cf
-- title:
--   DiagonalPermutation: certificate for the monomial source X0^3 X3^3
-- statement:
--   The sextic F of the DiagonalPermutation instance admits a diamond certificate for the single monomial source A1 = X0^3 * X3^3: there exist D, N and Q with Verify F A1 6 1 D N Q. This is one half of the monomial split A = A1 - A2 of the mission source A = X0^3 X3^3 - X1^3 X4^3. The other half is not a separate problem: the permutation (0 1)(3 4) preserves F exactly and sends A1 to A2 = X1^3 X4^3, so a certificate for A1 transports to one for A2 via Verify.signed_coordinate_transport, and the root certificate follows from the two by HasCertificate.finite_linear_combination with coefficients (1, -1).
-- source:
--   HodgeComputer.DiagonalPermutation mission (root be901a67): monomial split of the source A = X0^3 X3^3 - X1^3 X4^3, WORMHOLE round-5 card E2 (the split is one problem under the F-preserving permutation (0 1)(3 4)).

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation

theorem HodgeComputer.DiagonalPermutation.certificate_monomial_x0x3 :
    HodgeComputer.HasCertificate (n := HodgeComputer.DiagonalPermutation.n)
      HodgeComputer.DiagonalPermutation.F
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) *
        (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (3 : ℕ))
      HodgeComputer.DiagonalPermutation.d
      HodgeComputer.DiagonalPermutation.q := by sorry
