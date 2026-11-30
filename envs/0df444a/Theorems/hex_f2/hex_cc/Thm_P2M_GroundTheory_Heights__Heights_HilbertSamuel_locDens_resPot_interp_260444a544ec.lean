-- Prove2me | Theorems.hex_f2.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_locDens_resPot_interp_260444a544ec
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_locDens_resPot_interp_260444a544ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:27.41342+00:00
-- url     : https://prove2.me/theorems/f2cccfe9-f846-5b14-a41c-5863548e78aa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel loc Dens res Pot interp 260444a544ec: P2 M Ground Theory Heights  Heights Hilbert Samuel loc Dens res Pot interp 260444a544ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel loc Dens res Pot interp 260444a544ec construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel loc Dens res Pot interp 260444a544ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionInterpIntegral.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionInterpIntegral.lean#L15-L46

import Mathlib
import Definitions.hex_b8.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionInterpIntegral
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_a8.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionInterpIntegral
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_locDens_resPot_interp_260444a544ec (d : HSMDatum D Ω κ) {m₁ : ConeMetric ℂ (Ix κ)} (hm₁ : IsSmoothMetric m₁)
    (t : ℝ) (j : Fin d.R.A.n) {y : Fin D → ℂ} (hy : y ∈ (d.R.A.chart j).target) :
    locDens d.R.A (fun _ => resPot d (interp d.m m₁ t)) j y =
      ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * t ^ i * (1 - t) ^ (D - i) *
        locDens d.R.A (fun k : Fin D => if k.val < i then resPot d m₁ else resPot d d.m) j y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«locDens_resPot_interp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_locDens_resPot_interp_260444a544ec
