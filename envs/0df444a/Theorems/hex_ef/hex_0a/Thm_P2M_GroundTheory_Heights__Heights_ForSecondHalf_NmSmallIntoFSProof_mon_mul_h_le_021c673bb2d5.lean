-- Prove2me | Theorems.hex_ef.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_mon_mul_h_le_021c673bb2d5
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_mon_mul_h_le_021c673bb2d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:21.788139+00:00
-- url     : https://prove2.me/theorems/ef0ad3b6-cbe3-570f-be15-585301ff5806
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof mon mul h le 021c673bb2d5: P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof mon mul h le 021c673bb2d5
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof mon mul h le 021c673bb2d5 construction uses the P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof mon mul h le 021c673bb2d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L108-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L108-L141

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_mon_mul_h_le_021c673bb2d5 (A : HermLine ι) {CA : ℝ} (hCA0 : 0 ≤ CA)
    (hCA : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      A.h z ≤ CA * (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) A.a).h z)
    (M : ℕ) (e : K → ℕ) (he : ∀ k, (e k : ℤ) = M - A.a k) (i₀ : ∀ k, ι k) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ * A.h z ≤ CA * (fsH ι).h z ^ M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NmSmallIntoFSProof».«mon_mul_h_le» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_mon_mul_h_le_021c673bb2d5
