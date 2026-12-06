-- Prove2me | Theorems.hex_fc.hex_4d.Thm_ssc_d1_extension_recovery
-- name    : ssc_d1_extension_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:15.947704+00:00
-- url     : https://prove2.me/theorems/fc4d0578-b1d7-59b1-b9ea-4e5ec093f406
-- title:
--   Finite-precision tapered Hermite recovery in the two-level coefficient algebra
-- statement:
--   For a parameter polynomial valued in the two-level rational coefficient algebra, the approximate Taylor data at the actual shifted parameters determine every power-basis coordinate of the value at zero to the claimed precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, recovery in the coefficient basis. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_20.hex_49.Def_SscTowerJets

theorem ssc_d1_extension_recovery {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) {f : Polynomial ℚ} (mon : f.Monic) (ell j i : ℕ)
    (F : Polynomial (Ssc.D1.CoefficientTower f ell)) (degree : F.natDegree ≤ M*(2*2^a-1))
    (data : Ssc.D1.Grid a → Polynomial (Ssc.D1.CoefficientTower f ell)) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let coord := Ssc.D1.coordinateLinear mon ell j i
    let shift := fun t => Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X
    (∀ t ∈ nodes, ∀ k < order t, padicNorm 2 (coord ((data t).coeff k) -
      coord ((F.comp ((shift t).map (algebraMap ℚ _))).coeff k)) ≤
      1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.recoverLocalJets rep u h (fun t => Ssc.D1.projectPolynomial coord (data t)) -
      coord (F.eval 0)) ≤ 1/(2:ℚ)^p := by sorry
