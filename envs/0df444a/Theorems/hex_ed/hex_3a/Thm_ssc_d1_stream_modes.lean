-- Prove2me | Theorems.hex_ed.hex_3a.Thm_ssc_d1_stream_modes
-- name    : ssc_d1_stream_modes
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:26.571342+00:00
-- url     : https://prove2.me/theorems/ed3abfd1-9515-5ad4-9506-0bbc44992d33
-- title:
--   Depth-first mode traversal agrees with the exact enumeration
-- statement:
--   For any accumulator and callback, visiting feasible prefixes depth first has the same effect as folding over the complete ordered enumeration.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.5, low-weight mode enumeration. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

theorem ssc_d1_stream_modes {σ : Type} (emit : σ → List ℕ → σ) (tiers : List ℕ) (budget : ℕ)
    (revPath : List ℕ) (acc : σ) :
    Ssc.D1.visitExponents emit tiers budget revPath acc =
      (Ssc.D1.exponentLists tiers budget).foldl (fun a xs => emit a (revPath.reverse ++ xs)) acc := by sorry
