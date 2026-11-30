-- Prove2me | Theorems.hex_f7.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_valSpan_eq_e5a90c9a65d4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_valSpan_eq_e5a90c9a65d4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:03.318016+00:00
-- url     : https://prove2.me/theorems/f7e2bca5-342c-52d9-b88c-a51855d7227b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb val Span eq e5a90c9a65d4: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb val Span eq e5a90c9a65d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb val Span eq e5a90c9a65d4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb val Span eq e5a90c9a65d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L131-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L131-L187

import Mathlib
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageHilb
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_valSpan_eq_e5a90c9a65d4 {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix κ) (ι k₀) ℤ} {N : Matrix (ι k₀) (Ix κ) ℤ}
    {x : Ix κ → Ω} (hxy : IsBlockImage y k₀ M N x) (n : ℕ) :
    valSpan (NumbersDVR.blockWeight (GlobalTheory κ)) x (fun _ => n) = valSpan (NumbersDVR.blockWeight ι) y (Pi.single k₀ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageHilb».«valSpan_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_valSpan_eq_e5a90c9a65d4
