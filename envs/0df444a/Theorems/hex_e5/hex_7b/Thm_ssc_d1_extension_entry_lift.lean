-- Prove2me | Theorems.hex_e5.hex_7b.Thm_ssc_d1_extension_entry_lift
-- name    : ssc_d1_extension_entry_lift
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:29.852949+00:00
-- url     : https://prove2.me/theorems/e57b822e-6f65-50a6-b232-026a59322e46
-- title:
--   Creation-precision representatives stay fixed through recursion
-- statement:
--   A tensor entry is lifted to integer power-basis coordinates at its creation precision. Reducing the lift recovers the entry, and every larger precision gives the very same natural-number representatives in both quotient bases.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, canonical entry lifts. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_entry_lift {f : Polynomial ℤ} (mon : f.Monic) (positive : 0 < f.natDegree)
    (ell p : ℕ) (x : Ssc.D1.TruncatedExtension f p ell) :
    let z := Ssc.D1.canonicalIntegerLift mon ell p x
    let atPrec := fun q => Ssc.D1.mapTower (Int.castRingHom (Ssc.D1.Scalars q)) f
      (f.map (Int.castRingHom (Ssc.D1.Scalars q))) rfl ell z
    atPrec p=x ∧ ∀ q ≥ p, ∀ j < ell, ∀ i < f.natDegree,
      (Ssc.D1.towerCoordinate (mon.map _) ell (atPrec q) j i).val =
        (Ssc.D1.towerCoordinate (mon.map _) ell x j i).val := by sorry
