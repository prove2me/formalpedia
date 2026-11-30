-- Prove2me | Theorems.hex_f4.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_sup_le_iff_of_horiz_a38992d340e3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_sup_le_iff_of_horiz_a38992d340e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:26.21551+00:00
-- url     : https://prove2.me/theorems/f445d7c3-72f6-5c74-a5d6-9a9581913fee
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div sup le iff of horiz a38992d340e3: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div sup le iff of horiz a389
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div sup le iff of horiz a38992d340e3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div sup le iff of horiz a38992d340e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L131-L152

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_sup_le_iff_of_horiz_a38992d340e3 {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {c : κ} {l : Ix κ → ℤ}
    (hsp : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)))
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) {Q : Ideal (MRing (FinTwoTypeFamily κ))} (hQ : Q.IsPrime)
    (hH : IsHorizontal Q) (hR : IsRelevant Q) :
    twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockNum l} ≤ Q ↔
      twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockDen c} ≤ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockHorizDiv».«sup_le_iff_of_horiz» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_sup_le_iff_of_horiz_a38992d340e3
