-- Prove2me | Theorems.hex_e7.hex_d6.Thm_OAI_LeanBlast_CourtadeKumar_pairEntropyGap_le_quadratic
-- name    : OAI.LeanBlast.CourtadeKumar.pairEntropyGap_le_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:20:36.980905+00:00
-- url     : https://prove2.me/theorems/e7d6c472-0ed1-47df-9b00-f13b4068e0b2
-- title:
--   The pair entropy gap is at most $\log2\cdot b^2/(1-a^2)$
-- statement:
--   Let $\psi(v)=\frac{1+v}{2}\log(1+v)+\frac{1-v}{2}\log(1-v)$ and $h(v)=\log2-\psi(v)$. The pair entropy gap is $\Delta(a,b)=h(a)-\frac{h(a+b)+h(a-b)}{2}$. For real $a,b$ with $|a|+|b|<1$,
--   $$
--   \Delta(a,b)\le\log2\cdot\frac{b^2}{1-a^2}.
--   $$
--
--   The entropy lost when one coordinate of a function on the cube is averaged out is therefore at most $\log2$ times the normalized squared half-difference. This is the quadratic upper bound that sets the scale of the information-dissipation comparison.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/PairEntropy.lean#L194-L210

import Mathlib
import Definitions.hex_fa.hex_06.Def_CourtadeKumar
import Definitions.hex_d3.hex_3c.Def_OAI_Combinatorics_GotsmanLinial_Model__CourtadeKumar
import Definitions.hex_3a.hex_d9.Def_OAI_Combinatorics_GotsmanLinial_Statement__CourtadeKumar
import Definitions.hex_ac.hex_83.Def_OAI_InformationTheory_BooleanNoise_Basic
import Definitions.hex_d5.hex_22.Def_OAI_InformationTheory_BooleanNoise_FiniteNoise
import Definitions.hex_3b.hex_60.Def_OAI_InformationTheory_BooleanNoise_Statement
import Definitions.hex_0a.hex_a3.Def_OAI_InformationTheory_BooleanNoise_EntropyScalars
import Definitions.hex_83.hex_ab.Def_OAI_InformationTheory_BooleanNoise_FiniteDistribution
import Definitions.hex_bd.hex_83.Def_OAI_InformationTheory_BooleanNoise_Attainment
import Definitions.hex_7a.hex_7a.Def_OAI_InformationTheory_BooleanNoise_Rearrangement
import Definitions.hex_da.hex_60.Def_OAI_InformationTheory_BooleanNoise_CurvatureCertificates
import Definitions.hex_ad.hex_86.Def_OAI_InformationTheory_BooleanNoise_ComparisonEstimates
import Definitions.hex_fc.hex_d7.Def_OAI_InformationTheory_BooleanNoise_InverseScalars
import Definitions.hex_de.hex_95.Def_OAI_InformationTheory_BooleanNoise_EntropySeries
import Definitions.hex_c6.hex_2a.Def_OAI_InformationTheory_BooleanNoise_EntropyBounds
import Definitions.hex_27.hex_70.Def_OAI_InformationTheory_BooleanNoise_MediumCurvature
import Definitions.hex_65.hex_17.Def_OAI_InformationTheory_BooleanNoise_CurvatureBounds
import Definitions.hex_28.hex_4e.Def_OAI_InformationTheory_BooleanNoise_LRegularity
import Definitions.hex_cb.hex_1a.Def_OAI_InformationTheory_BooleanNoise_SemigroupFlow
import Definitions.hex_3d.hex_1d.Def_OAI_InformationTheory_BooleanNoise_CubeSplits
import Definitions.hex_82.hex_f7.Def_OAI_InformationTheory_BooleanNoise_PairEntropy

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar

theorem OAI.LeanBlast.CourtadeKumar.pairEntropyGap_le_quadratic (a b : ℝ) (h : |a| + |b| < 1) :
    pairEntropyGap a b ≤ ell * (b ^ 2 / (1 - a ^ 2)) := by sorry
