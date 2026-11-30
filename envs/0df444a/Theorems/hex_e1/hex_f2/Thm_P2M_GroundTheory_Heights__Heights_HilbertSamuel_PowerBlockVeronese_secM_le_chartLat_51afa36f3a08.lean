-- Prove2me | Theorems.hex_e1.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_le_chartLat_51afa36f3a08
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_le_chartLat_51afa36f3a08
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:01:04.012136+00:00
-- url     : https://prove2.me/theorems/e1f2f5ff-6057-5a7a-af2d-82b17fdbd23b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M le chart Lat 51afa36f3a08: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M le chart Lat 51af
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M le chart Lat 51afa36f3a08 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese sec M le chart Lat 51afa36f3a08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L124-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L124-L153

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_le_chartLat_51afa36f3a08 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {m N : ℕ} {v : Fin N → Ω}
    (hv : ∀ t, v t ∈ chartLat y a m) (n : ℕ) :
    secM (addBlock y v) (blockDeg (none : Option K) n) ≤ chartLat y a (m * n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«secM_le_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_le_chartLat_51afa36f3a08
