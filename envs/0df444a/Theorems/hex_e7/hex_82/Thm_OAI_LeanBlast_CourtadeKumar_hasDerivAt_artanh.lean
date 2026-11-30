-- Prove2me | Theorems.hex_e7.hex_82.Thm_OAI_LeanBlast_CourtadeKumar_hasDerivAt_artanh
-- name    : OAI.LeanBlast.CourtadeKumar.hasDerivAt_artanh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T10:53:06.066574+00:00
-- url     : https://prove2.me/theorems/e7820202-d6d3-48e6-a5f7-20e5d33236ed
-- title:
--   The derivative of $\operatorname{artanh}$ on $(-1,1)$
-- statement:
--   For every $v\in(-1,1)$,
--   $$
--   \frac{d}{dv}\operatorname{artanh}v=\frac{1}{1-v^2}.
--   $$
--
--   Hence $\psi''(v)=1/(1-v^2)$ for the entropy function $\psi$. This second derivative enters every curvature computation of the argument.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/EntropyScalars.lean#L140-L157

import Mathlib
import Definitions.hex_fa.hex_06.Def_CourtadeKumar
import Definitions.hex_d3.hex_3c.Def_OAI_Combinatorics_GotsmanLinial_Model__CourtadeKumar
import Definitions.hex_3a.hex_d9.Def_OAI_Combinatorics_GotsmanLinial_Statement__CourtadeKumar
import Definitions.hex_ac.hex_83.Def_OAI_InformationTheory_BooleanNoise_Basic
import Definitions.hex_d5.hex_22.Def_OAI_InformationTheory_BooleanNoise_FiniteNoise
import Definitions.hex_3b.hex_60.Def_OAI_InformationTheory_BooleanNoise_Statement
import Definitions.hex_0a.hex_a3.Def_OAI_InformationTheory_BooleanNoise_EntropyScalars

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Set Filter
open scoped Topology

theorem OAI.LeanBlast.CourtadeKumar.hasDerivAt_artanh {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - v ^ 2)) v := by sorry
