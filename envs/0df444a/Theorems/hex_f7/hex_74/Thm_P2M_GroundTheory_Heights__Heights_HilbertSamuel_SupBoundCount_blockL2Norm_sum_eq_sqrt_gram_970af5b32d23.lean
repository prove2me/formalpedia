-- Prove2me | Theorems.hex_f7.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_sum_eq_sqrt_gram_970af5b32d23
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_sum_eq_sqrt_gram_970af5b32d23
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:34:32.982582+00:00
-- url     : https://prove2.me/theorems/f77493fb-1629-4987-94ec-d68a9f1cb539
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm sum eq sqrt gram 970af5b32d23: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm sum eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm sum eq sqrt gram 970af5b32d23 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm sum eq sqrt gram 970af5b32d23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L269-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L269-L274

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_sum_eq_sqrt_gram_970af5b32d23 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (m : Fin r → ℤ) :
    blockL2Norm d n (∑ k, m k • f k) = Real.sqrt ((fun k => (m k : ℝ)) ⬝ᵥ
      (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ fun k => (m k : ℝ))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«blockL2Norm_sum_eq_sqrt_gram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_sum_eq_sqrt_gram_970af5b32d23
