-- Prove2me | Theorems.hex_fd.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ringKrullDim_eq_26d15bdbfd5e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ringKrullDim_eq_26d15bdbfd5e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:57.454321+00:00
-- url     : https://prove2.me/theorems/fd06ea3b-8ed3-5181-9664-9b07d4ae31f4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic ring Krull Dim eq 26d15bdbfd5e: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic ring Krull Dim eq 26
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic ring Krull Dim eq 26d15bdbfd5e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic ring Krull Dim eq 26d15bdbfd5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L17-L32

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageArithmetic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ringKrullDim_eq_26d15bdbfd5e (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ringKrullDim (MRing ι ⧸ mCoordIdeal y) =
      (((Algebra.trdeg ℤ (CoordinateConeArithVar.ratioField y c)).toENat + Fintype.card K + 1 : ℕ∞) :
        WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageArithmetic».«ringKrullDim_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ringKrullDim_eq_26d15bdbfd5e
