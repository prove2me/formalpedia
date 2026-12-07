-- Prove2me | Theorems.hex_ec.hex_b3.Thm_CityElGamal_ow_le_cdh
-- name    : CityElGamal.ow_le_cdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:49.829627+00:00
-- url     : https://prove2.me/theorems/ecb35fc7-02f0-5783-9203-67b5f0a328d5
-- title:
--   CDH ⇒ one-wayness of ElGamal (with equality)
-- statement:
--   Let $g$ generate $G$. For every ElGamal inverter $I$ (which, given $pk=g^x$ and $(g^r, g^{xr}m)$ for uniform $x,r\in\mathbb{Z}_{|G|}$ and uniform $m\in G$, tries to output $m$),
--   $$\mathrm{Adv}^{\mathrm{ow}}_g(I) = \mathrm{Adv}^{\mathrm{cdh}}_g(\mathsf{cdhOfOW}(I)),$$
--   where the fixed reduction on $(X,Y)$ samples $s$, asks $I$ to decrypt $(Y,g^s)$ under $X$, and outputs $g^s m^{-1}$.
-- source:
--   T. ElGamal, A public key cryptosystem and a signature scheme based on discrete logarithms, IEEE Trans. Inf. Theory 31(4), 1985, https://doi.org/10.1109/TIT.1985.1057074; D. Boneh and V. Shoup, A Graduate Course in Applied Cryptography, Chapter 11 (hashed ElGamal / ElGamal in the random-oracle model from CDH; one-time CCA-secure DEMs and KEM/DEM hybrid encryption), https://toc.cryptobook.us

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- CDH ⇒ one-wayness of ElGamal, with equality: if `g` generates `G`, every ElGamal
inverter `I` has exactly the CDH advantage of the fixed reduction `cdhOfOW g I`. -/
theorem ow_le_cdh {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (hg : orderOf g = Fintype.card G) (I : OWAdv G) :
    advOW g I = advCDH g (cdhOfOW g I) := by sorry

end CityElGamal
