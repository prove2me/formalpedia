-- Prove2me | Theorems.hex_f9.hex_28.Thm_ssc_d1_crossing_form
-- name    : ssc_d1_crossing_form
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:31.698616+00:00
-- url     : https://prove2.me/theorems/f9283f42-3373-5ccc-91be-bf9e7b817509
-- title:
--   Factor a crossing row into the weighted source forms
-- statement:
--   For all real columns of a tile their total interaction with its crossing row is a sum of the weighted tile forms. The normalized row coefficients do not depend on the column assignment. This includes an empty tile.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, weighted row and source forms. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_30.hex_2c.Def_SscCrossing

theorem ssc_d1_crossing_form {R : Type} [CommRing R] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a m : ℕ} (base t : Ssc.D1.Grid a) (different : t≠base) (p : ℕ) (z : R) (precision : (2:R)^(p+1)=0)
    (x y₀ : ℕ) (sameBit : x.testBit (Ssc.D1.gridLevel (t-base)) = y₀.testBit (Ssc.D1.gridLevel (t-base)))
    (j : Fin m → ℕ) (r : Fin m → Ssc.D1.Grid a)
    (tile : ∀ c, ((r c).val:ℤ)=(base.val:ℤ)+y₀-x+2^(Ssc.D1.gridLevel (t-base)+1)*j c) :
    ∃ (quotient : ℕ → R) (W : Fin m → Polynomial Ssc.D1.dyadicIntegers),
      (∀ c, (W c).map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t (r c)) ∧
      ∀ X : Fin m → R, ∑ c, (W c).eval₂ hom z * X c =
        (Finset.range p).sum (fun b => quotient b * (2^(b+1) * ∑ c, (j c:R)^b * X c)) := by sorry
