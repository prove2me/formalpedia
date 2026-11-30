-- Prove2me | Theorems.hex_fb.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_sum_words_7d9ce627e87f
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_sum_words_7d9ce627e87f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:31.079811+00:00
-- url     : https://prove2.me/theorems/fba072c8-532c-5a13-a68d-53fe72590394
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment sum words 7d9ce627e87f: P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment sum words 7d9ce627e87f
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment sum words 7d9ce627e87f construction uses the P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment sum words 7d9ce627e87f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L51-L58

import Mathlib
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Definitions.hex_9d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreMoment
import Definitions.hex_cf.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreFubini
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagFibreMoment

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_sum_words_7d9ce627e87f (k : ℕ) :
    ∑ i ∈ Finset.range k, ((X 0 - X 1) * X 0 ^ (2 * i) * X 1 ^ (2 * k - 1 - 2 * i) : MvPolynomial (Fin 2) ℝ) =
      gPoly k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagFibreMoment».«sum_words» := P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_sum_words_7d9ce627e87f
