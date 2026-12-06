-- Prove2me | Theorems.hex_fe.hex_54.Thm_ssc_d1_call_polynomial
-- name    : ssc_d1_call_polynomial
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.262827+00:00
-- url     : https://prove2.me/theorems/fe54c92d-e668-549d-856a-ffaed6d674fa
-- title:
--   The actual deformation polynomial has the required degree, value and integral shifted data
-- statement:
--   For the finite grid kernel on packed port pairs, the call polynomial has degree at most M(2L-1), yields the input contraction at zero, and after every grid shift is the image of a polynomial over the integral coefficient algebra.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.4, full interpolation polynomial. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8b.hex_82.Def_SscGridKernel

theorem ssc_d1_call_polynomial {A K : Type} [CommRing A] [CommRing K] [Algebra ℚ K]
    (lift : Ssc.D1.dyadicIntegers →+* A) (into : A →+* K)
    (commutes : into.comp lift=(algebraMap ℚ K).comp Ssc.D1.dyadicIntegers.subtype)
    {a n : ℕ} (b : Ssc.D1.Grid a) (slot : Fin n → Fin n → Option (Ssc.D1.Grid a))
    (diagonal : ∀ i j, slot i j=some b ↔ i=j) (left right : (Fin n → Bool) → A) :
    let F := Ssc.D1.callPolynomial b slot (into ∘ left) (into ∘ right)
    F.natDegree ≤ n*(2*2^a-1) ∧
      F.eval 0=into (Finset.univ.sum (fun x => left x*right x)) ∧
      ∀ t, ∃ G : Polynomial A,
        G.map into=F.comp ((Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
          Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X).map (algebraMap ℚ K)) := by sorry
