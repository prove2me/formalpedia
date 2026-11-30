-- Prove2me | Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_proof_c12f2123a99c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_proof_c12f2123a99c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:00.981582+00:00
-- url     : https://prove2.me/theorems/df318998-4607-4c96-a4fc-a172b2bf06c4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound proof c12f2123a99c: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound proof c12f2123a99c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound proof c12f2123a99c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound proof c12f2123a99c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneQuotientBound.lean#L168-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneQuotientBound.lean#L168-L207

import Mathlib
import Definitions.hex_35.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneQuotientBound
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
import Theorems.hex_70.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartDenominator_proof_bf9949ab67ca
import Theorems.hex_a5.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneSectionBound_proof_0c004579f196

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open HyperplaneQuotientBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_proof_c12f2123a99c (hR : HyperplaneRegularSection.Statement)
    (hS : DiagonalSectionDifference.Statement) (hF : SectionLatticeFinite.Statement) :
    HyperplaneQuotientBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneQuotientBound».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_proof_c12f2123a99c
