-- Prove2me | Theorems.hex_f0.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_block_ne_zero_0b9973833236
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_block_ne_zero_0b9973833236
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:33:10.965128+00:00
-- url     : https://prove2.me/theorems/f056d75a-858c-5b72-9ae3-7fec2e4f2b1f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound block ne zero 0b9973833236: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound block ne zero 0b99738332
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound block ne zero 0b9973833236 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound block ne zero 0b9973833236 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPrimeBound.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPrimeBound.lean#L16-L26

import Mathlib
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_79.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartPrimePowerInverse
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPrimeBound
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_block_ne_zero_0b9973833236 {y : (Σ k, ι k) → Ω} {e : K → ℕ} {f : MRing ι}
    (he : ∀ k, 1 ≤ e k) (hf : IsMultiHomog f e) (hy : aeval y f ≠ 0) (k : K) : ∃ i, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPrimeBound».«block_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_block_ne_zero_0b9973833236
