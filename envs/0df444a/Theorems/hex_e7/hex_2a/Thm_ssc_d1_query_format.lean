-- Prove2me | Theorems.hex_e7.hex_2a.Thm_ssc_d1_query_format
-- name    : ssc_d1_query_format
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.074404+00:00
-- url     : https://prove2.me/theorems/e72a26fe-fc43-5cd5-947b-5672c84951ac
-- title:
--   The actual vertex input is a nonblank word beginning with one
-- statement:
--   Every vertex query at positive scale can be copied and its new first cell recognized after the unary spacer. Embedded separators in the network or vertex data remain valid symbols.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, protected vertex calls. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b7.hex_c1.Def_SscContraction

theorem ssc_d1_query_format (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool) (positive : 0<I.s) :
    Ssc.Symbol.blank∉Ssc.D1.query I v args ∧ (Ssc.D1.query I v args).headD .blank=.one := by sorry
