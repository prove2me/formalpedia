-- Prove2me | Theorems.hex_e2.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_gram_quad_4abe9456f6b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_gram_quad_4abe9456f6b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:43.625339+00:00
-- url     : https://prove2.me/theorems/e2aaab0d-4afa-4651-af24-a3f7b7313fa5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count gram quad 4abe9456f6b6: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count gram quad 4abe9456f6b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count gram quad 4abe9456f6b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count gram quad 4abe9456f6b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L218-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L218-L234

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_gram_quad_4abe9456f6b6 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (a : Fin r → ℝ) :
    a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a) =
      (1 / 2) * ((∫ x, ‖comb f a (blockPt d x)‖ ^ 2 / d.A.h (blockPt d x) ^ (2 * n) ∂d.dV) +
        ∫ x, ‖comb f a (conjPt (blockPt d x))‖ ^ 2 / d.A.h (conjPt (blockPt d x)) ^ (2 * n) ∂d.dV) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«gram_quad» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_gram_quad_4abe9456f6b6
