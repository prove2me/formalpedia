-- Prove2me | Theorems.hex_ec.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_val_045cb9ae0d64
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_val_045cb9ae0d64
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:55.250759+00:00
-- url     : https://prove2.me/theorems/ec62d584-5980-5dc5-af09-3db9a3d301bb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section val eq val 045cb9ae0d64: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section val eq val 045cb9ae0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section val eq val 045cb9ae0d64 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section val eq val 045cb9ae0d64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L319-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L319-L335

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_val_045cb9ae0d64 (z : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0)
    (hz : KH.cechD ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0 z = 0) (c₀ c : ∀ k, ι k)
    (hc₀ : ∀ k, y ⟨k, c₀ k⟩ ≠ 0) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : val y z c = val y z c₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«val_eq_val» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_val_045cb9ae0d64
