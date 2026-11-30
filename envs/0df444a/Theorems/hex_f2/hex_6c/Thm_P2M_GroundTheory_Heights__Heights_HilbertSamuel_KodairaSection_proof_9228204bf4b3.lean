-- Prove2me | Theorems.hex_f2.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:58.568993+00:00
-- url     : https://prove2.me/theorems/f26c46b5-4a13-5298-b1d1-e79ec4d38977
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Kodaira Section proof 9228204bf4b3: P2 M Ground Theory Heights  Heights Hilbert Samuel Kodaira Section proof 9228204bf4b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Kodaira Section proof 9228204bf4b3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Kodaira Section proof 9228204bf4b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKodairaSection.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKodairaSection.lean#L38-L51

import Mathlib
import Definitions.hex_ef.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaSection
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3 (hN : NefOnGenericOfSemipos.Statement)
    (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) (hK : KodairaGeneric.Statement)
    (hC : ChartDenominator.Statement) (hS : SectionSupBound.Statement) : KodairaSection.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KodairaSection».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3
