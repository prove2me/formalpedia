-- Prove2me | Theorems.hex_df.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_den_rel_2ff628dfd2d2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_den_rel_2ff628dfd2d2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:17:57.610884+00:00
-- url     : https://prove2.me/theorems/df19b207-e09e-51cf-8ac7-efc3c6d762b4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div den rel 2ff628dfd2d2: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div den rel 2ff628dfd2d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div den rel 2ff628dfd2d2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div den rel 2ff628dfd2d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L98-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L98-L116

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_den_rel_2ff628dfd2d2 {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {c : κ} {l : Ix κ → ℤ}
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ j₀ : κ, (d : MRing (FinTwoTypeFamily κ)) * X ⟨0, c⟩ * X ⟨1, j₀⟩ ∈
      twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockNum l} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockHorizDiv».«den_rel» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_den_rel_2ff628dfd2d2
