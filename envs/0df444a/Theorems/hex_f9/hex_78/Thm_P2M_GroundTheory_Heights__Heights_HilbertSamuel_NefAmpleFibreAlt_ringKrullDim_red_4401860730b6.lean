-- Prove2me | Theorems.hex_f9.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ringKrullDim_red_4401860730b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ringKrullDim_red_4401860730b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:24:55.598866+00:00
-- url     : https://prove2.me/theorems/f978aade-a7c5-5ba4-af70-e155d8e912a9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ring Krull Dim red 4401860730b6: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ring Krull Dim red 440186
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ring Krull Dim red 4401860730b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ring Krull Dim red 4401860730b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L39-L45

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
variable {K : Type} {ι : K → Type} (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ringKrullDim_red_4401860730b6 {J : Ideal (MRing ι)} (hp : ((p : ℕ) : MRing ι) ∈ J) :
    ringKrullDim (MRingOver (ZMod p) ι ⧸ J.map (red p)) = ringKrullDim (MRing ι ⧸ J) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefAmpleFibreAlt».«ringKrullDim_red» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ringKrullDim_red_4401860730b6
