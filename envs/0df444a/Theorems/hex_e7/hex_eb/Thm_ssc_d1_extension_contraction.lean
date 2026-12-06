-- Prove2me | Theorems.hex_e7.hex_eb.Thm_ssc_d1_extension_contraction
-- name    : ssc_d1_extension_contraction
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.762801+00:00
-- url     : https://prove2.me/theorems/e7eb8b15-2081-5adb-8d4e-0b58d2807e39
-- title:
--   Contraction in the coefficient tower returns the original input residue
-- statement:
--   Embedding the individual entries of an ordered-port tensor network and contracting in the truncated extension reproduces each base coefficient of the originally defined contraction, including scalar vertices and parallel edges.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.7, extraction of the original contraction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension
import Definitions.hex_b7.hex_c1.Def_SscContraction

theorem ssc_d1_extension_contraction (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) (f : Polynomial (Ssc.D1.Coeff I))
    (mon : f.Monic) (positive : 0 < f.natDegree) (prec : 0 < I.prec) :
    let embed := Ssc.D1.intoTower f I.ell
    let extended := Finset.univ.sum (fun x : Fin I.edges → Bool =>
      Finset.univ.prod (fun v : Fin I.left => embed (entry (.inl v) ((I.leftPort v).map x))) *
      Finset.univ.prod (fun v : Fin I.right => embed (entry (.inr v) ((I.rightPort v).map x))))
    ∀ j < I.ell, Ssc.D1.baseCoordinate mon I.ell extended j = (Ssc.D1.value I entry).coeff j := by sorry
