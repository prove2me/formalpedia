-- Prove2me | Theorems.hex_fb.hex_3b.Thm_ssc_d1_tile_expansion
-- name    : ssc_d1_tile_expansion
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:29.844311+00:00
-- url     : https://prove2.me/theorems/fb3be31a-4e87-50fe-bd85-362d9fe03369
-- title:
--   Weighted expansion in one crossing tile
-- statement:
--   At precision p+1 the unit-normalized column interaction is a polynomial in the column tile index of degree below p. The coefficient for mode b is divisible by two to the power b+1.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, Equation (D.12), crossing tile expansion. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_30.hex_2c.Def_SscCrossing

theorem ssc_d1_tile_expansion {R : Type} [CommRing R] (p a i v : ℕ) (va : v ≤ a) (vi : v ≤ i)
    (d : ℤ) (odd : Odd d) (z diagonal j entry : R) (precision : (2:R)^(p+1)=0)
    (normalized : ((d:R) + 2^(a+1-v)*z - 2^(i+1-v)*j)*entry =
      2^(a+1-v)*z*diagonal) :
    entry = (Finset.range p).sum (fun b => Ssc.D1.tileCoefficient a i v d z diagonal b * j^b) ∧
    ∀ b, (2:R)^(b+1) ∣ Ssc.D1.tileCoefficient a i v d z diagonal b := by sorry
