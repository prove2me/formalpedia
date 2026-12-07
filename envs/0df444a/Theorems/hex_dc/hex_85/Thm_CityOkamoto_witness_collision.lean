-- Prove2me | Theorems.hex_dc.hex_85.Thm_CityOkamoto_witness_collision
-- name    : CityOkamoto.witness_collision
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:56.099289+00:00
-- url     : https://prove2.me/theorems/dc859ba4-32f4-5863-aa30-774fb47a9321
-- title:
--   Two Okamoto witnesses give the discrete logarithm
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$. If $g^{x_1}W^{x_2}=g^{y_1}W^{y_2}$ and $y_2\ne x_2$, then $$W=g^{(x_1-y_1)(y_2-x_2)^{-1}}.$$
-- source:
--   https://cryptology.city

import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity

namespace CityOkamoto


/-- **Two Okamoto witnesses give the discrete logarithm of `g₂`.** If
`g^{x₁} W^{x₂} = g^{y₁} W^{y₂}` and `y₂ ≠ x₂`, then `W = g^{(x₁ - y₁)(y₂ - x₂)⁻¹}`. -/
theorem witness_collision {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (W : G) (x₁ x₂ y₁ y₂ : ZMod p)
    (hxy : g ^ x₁.val * W ^ x₂.val = g ^ y₁.val * W ^ y₂.val) (hne : y₂ ≠ x₂) :
    W = g ^ ((x₁ - y₁) * (y₂ - x₂)⁻¹).val := by sorry

end CityOkamoto
