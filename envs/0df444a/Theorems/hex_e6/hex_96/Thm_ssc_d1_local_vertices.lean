-- Prove2me | Theorems.hex_e6.hex_96.Thm_ssc_d1_local_vertices
-- name    : ssc_d1_local_vertices
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.930339+00:00
-- url     : https://prove2.me/theorems/e696eda5-4e1d-5bf4-8b05-3b428b4a3c31
-- title:
--   Retained vertices evaluate from the bits of their own group
-- statement:
--   If the incident ports of each retained vertex carry its group label, the product of all vertex entries factors over the products computed using just the bits in each group.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, the child networks and their descriptions. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments

theorem ssc_d1_local_vertices {R : Type} [CommMonoid R] {n r V : ℕ} (side : Fin n → Fin r) (label : Fin V → Fin r)
    (ports : Fin V → List (Fin n)) (entry : Fin V → List Bool → R)
    (inGroup : ∀ v, ∀ e∈ports v, side e=label v) (x : Fin n → Bool) :
    Ssc.D1.vertexProduct ports entry x =
      ∏ g, Ssc.D1.localVertexProduct side label ports entry g (Ssc.D1.readGroups side x g) := by sorry
