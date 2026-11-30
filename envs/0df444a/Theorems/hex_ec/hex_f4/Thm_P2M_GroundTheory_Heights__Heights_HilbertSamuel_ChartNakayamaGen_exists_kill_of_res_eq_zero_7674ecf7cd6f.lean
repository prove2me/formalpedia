-- Prove2me | Theorems.hex_ec.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_kill_of_res_eq_zero_7674ecf7cd6f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_kill_of_res_eq_zero_7674ecf7cd6f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:41.085901+00:00
-- url     : https://prove2.me/theorems/ecf4d8be-7176-47e1-a2c3-73cb9c03dd37
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists kill of res eq zero 7674ecf7cd6f: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists kill of res
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists kill of res eq zero 7674ecf7cd6f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists kill of res eq zero 7674ecf7cd6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGen.lean#L41-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGen.lean#L41-L62

import Mathlib
import Definitions.hex_32.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartNakayamaGen
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
import Definitions.hex_02.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGen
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_kill_of_res_eq_zero_7674ecf7cd6f {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (c c' : ∀ k, ι k)
    (w : LocalizedModule (KH.cellMon S (chart c').1) M)
    (hw : KH.cellRes S M (chart c').1 (fun k => ({c k, c' k} : Finset (ι k))) w = 0) :
    ∃ e : ℕ, chartMon (S := S) c (fun _ => e) • w = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«exists_kill_of_res_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_kill_of_res_eq_zero_7674ecf7cd6f
