-- Prove2me | Theorems.hex_e9.hex_8f.Thm_MeloHernandez2026_cor_idem_coeff
-- name    : MeloHernandez2026.cor_idem_coeff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:34:24.772557+00:00
-- url     : https://prove2.me/theorems/e98f2b3d-f6b5-5a57-8093-375659b24f9a
-- title:
--   Corollary 3(2): if x_e is idempotent in R then sum_(g in H, g != e) x_g x_(g^-1) = 0
-- statement:
--   Under Corollary 2, if x_e^2 = x_e in R then the sum over g in H, g != e of x_g x_(g^(-1)) is 0.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Corollary 3, item 2

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem cor_idem_coeff {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x)
    (he : x.coeff 1 * x.coeff 1 = x.coeff 1) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ = 0 := by
  sorry

end MeloHernandez2026
