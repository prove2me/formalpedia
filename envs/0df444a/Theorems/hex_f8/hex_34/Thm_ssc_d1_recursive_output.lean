-- Prove2me | Theorems.hex_f8.hex_34.Thm_ssc_d1_recursive_output
-- name    : ssc_d1_recursive_output
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:54.429993+00:00
-- url     : https://prove2.me/theorems/f834b147-c7ee-55ba-ada5-cdad192aa4be
-- title:
--   The recursive algorithm returns the original input's entire D.1 output word
-- statement:
--   For every entry function and positive precision and truncation, the root embedding, the edge-decreasing recursion, and extraction of the base coordinates produce exactly the requested output bits.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, output of the full recursion. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_14.hex_d7.Def_SscSchedule

theorem ssc_d1_recursive_output (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) {f : Polynomial ℤ} (mon : f.Monic)
    (degree : 0<f.natDegree) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (ell : 0<I.ell) (prec : 0<I.prec) :
    Ssc.D1.treeOutput I entry mon = Ssc.D1.record I (Ssc.D1.value I entry) := by sorry
