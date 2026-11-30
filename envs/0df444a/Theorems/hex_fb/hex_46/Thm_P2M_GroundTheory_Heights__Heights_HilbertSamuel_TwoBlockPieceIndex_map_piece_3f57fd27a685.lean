-- Prove2me | Theorems.hex_fb.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_map_piece_3f57fd27a685
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_map_piece_3f57fd27a685
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:36.690145+00:00
-- url     : https://prove2.me/theorems/fb46c439-adf8-5167-931a-ac5d5d342bde
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index map piece 3f57fd27a685: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index map piece 3f57fd27a685
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index map piece 3f57fd27a685 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index map piece 3f57fd27a685 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L89-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L89-L129

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_map_piece_3f57fd27a685 [DecidableEq K] (y : (Σ k, ι k) → Ω) {g : MRing ι} {e : K → ℕ} (hg : IsMultiHomog g e)
    (k : K) (m : K → ℕ) :
    ((mCoordIdeal y ⊔ Ideal.span (Set.range fun j : ι k => g * X ⟨k, j⟩)).restrictScalars ℤ ⊓
        mHom ι (m + (e + Pi.single k 1))).map (aeval y).toLinearMap =
      (Submodule.span ℤ (Set.range fun j : ι k => y ⟨k, j⟩) * evPiece y m).map
        (LinearMap.mulLeft ℤ (aeval y g)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockPieceIndex».«map_piece» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_map_piece_3f57fd27a685
