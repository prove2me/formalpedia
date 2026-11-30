-- Prove2me | Theorems.hex_ee.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_smul_mem_span_of_mem_span_5603832cb1fc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_smul_mem_span_of_mem_span_5603832cb1fc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:18:15.835003+00:00
-- url     : https://prove2.me/theorems/ee4c2d9e-d3d7-564c-a471-c41488dadef9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists smul mem span of mem span 5603832cb1fc: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists smul m
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists smul mem span of mem span 5603832cb1fc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists smul mem span of mem span 5603832cb1fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L125-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L125-L151

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_smul_mem_span_of_mem_span_5603832cb1fc {T : Submonoid (MRingOver S ι)} {M : Type} [AddCommGroup M]
    [Module (MRingOver S ι) M] {Z : Set (LocalizedModule T M)} {w : LocalizedModule T M}
    (hw : w ∈ Submodule.span (Localization T) Z) :
    ∃ v ∈ T, v • w ∈ Submodule.span (MRingOver S ι) Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«exists_smul_mem_span_of_mem_span» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_smul_mem_span_of_mem_span_5603832cb1fc
