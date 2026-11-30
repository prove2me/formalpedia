-- Prove2me | Theorems.hex_e1.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_continuous_coeff_aeval_aadaddc183df
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_continuous_coeff_aeval_aadaddc183df
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:07:22.144131+00:00
-- url     : https://prove2.me/theorems/e1d2e069-f2a1-5864-a936-ac3bd27ee7bc
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment continuous coeff aeval aadaddc183df: P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment continuous coeff aeval aadaddc183df
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment continuous coeff aeval aadaddc183df construction uses the P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment continuous coeff aeval aadaddc183df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L34-L49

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

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_continuous_coeff_aeval_aadaddc183df (Q : MvPolynomial (Fin 2) ℝ) (m : Fin 3 →₀ ℕ) :
    Continuous (coeff m (aeval ![dotPoly (Prod.fst : S2 × S2 → S2), dotPoly Prod.snd] Q)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagFibreMoment».«continuous_coeff_aeval» := P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_continuous_coeff_aeval_aadaddc183df
