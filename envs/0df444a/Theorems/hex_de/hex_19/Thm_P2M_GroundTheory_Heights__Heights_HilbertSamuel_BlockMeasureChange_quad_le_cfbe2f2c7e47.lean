-- Prove2me | Theorems.hex_de.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_le_cfbe2f2c7e47
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_le_cfbe2f2c7e47
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:03.640905+00:00
-- url     : https://prove2.me/theorems/de19b579-7822-5d05-8bf1-98f2c40cd7dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad le cfbe2f2c7e47: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad le cfbe2f2c7e47
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad le cfbe2f2c7e47 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad le cfbe2f2c7e47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L50-L73

import Mathlib
import Definitions.hex_e4.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockMeasureChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory Matrix
  SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_le_cfbe2f2c7e47 (d d' : HSMBlockDatum D K ι Ω) (hy : d'.y = d.y) (hk : d'.k₀ = d.k₀) (hA : d'.A = d.A) (n : ℕ)
    {r : ℕ} (f : Fin r → MRing ι) (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) {c : ℝ} (hc : 0 < c)
    (hsup : ∀ F : MRing ι, IsMultiHomog F (blockDeg d.k₀ n) → ∀ z ∈ mcPts (mCoordIdeal d.y),
      ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n F) (a : Fin r → ℝ) :
    a ⬝ᵥ (blockGram d' n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a) ≤
      c ^ 2 * (a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockMeasureChange».«quad_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_le_cfbe2f2c7e47
