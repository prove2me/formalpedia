-- Prove2me | Theorems.hex_e6.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_dvd_of_mem_pair_d512b4969d1f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_dvd_of_mem_pair_d512b4969d1f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:28.038693+00:00
-- url     : https://prove2.me/theorems/e632fd8f-d4ac-5884-960b-5dc00873f4c5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen dvd of mem pair d512b4969d1f: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen dvd of mem pair d512b4969d1f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen dvd of mem pair d512b4969d1f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen dvd of mem pair d512b4969d1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L116-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L116-L145

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_dvd_of_mem_pair_d512b4969d1f {c c' : ∀ k, ι k} {v : MRingOver S ι}
    (hv : v ∈ KH.cellMon S (fun k => ({c k, c' k} : Finset (ι k)))) :
    ∃ e : ℕ, v ∣ chartMon c (fun _ => e) * chartMon c' (fun _ => e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«dvd_of_mem_pair» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_dvd_of_mem_pair_d512b4969d1f
