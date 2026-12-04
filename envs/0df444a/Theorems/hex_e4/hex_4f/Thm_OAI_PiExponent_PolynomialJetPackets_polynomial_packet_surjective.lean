-- Prove2me | Theorems.hex_e4.hex_4f.Thm_OAI_PiExponent_PolynomialJetPackets_polynomial_packet_surjective
-- name    : OAI.PiExponent.PolynomialJetPackets.polynomial_packet_surjective
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:08.29018+00:00
-- url     : https://prove2.me/theorems/e44f8807-c12f-5d20-994d-6a77cde2fd45
-- title:
--   Finite weighted coefficient packets are realized by polynomials
-- statement:
--   For the given positive weights and cutoff, projecting polynomials to their coefficients below the cutoff is surjective.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/PolynomialJetPackets.lean#L10-L26

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

noncomputable section
namespace PiExponent.PolynomialJetPackets
open MvPowerSeries JetGeometry

theorem polynomial_packet_surjective {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun p : MvPolynomial (Fin n) R =>
      rationalCoefficientPacket v H (p : MvPowerSeries (Fin n) R)) := by sorry

end PiExponent.PolynomialJetPackets

end

end OAI
