-- Prove2me | Theorems.hex_fc.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_exists_coord_ne_zero_88ee2958017e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_exists_coord_ne_zero_88ee2958017e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:07.388168+00:00
-- url     : https://prove2.me/theorems/fca1e5a4-edf2-521e-ac1a-5125c56d9bb3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation exists coord ne zero 88ee2958017e: P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation exists coord ne zero 88
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation exists coord ne zero 88ee2958017e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation exists coord ne zero 88ee2958017e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUpperNormalisation.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUpperNormalisation.lean#L30-L35

import Mathlib
import Definitions.hex_ef.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUpperNormalisation
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.UpperNormalisation
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_exists_coord_ne_zero_88ee2958017e {y : (Σ k, ι k) → Ω} {d : ℕ} (h : IsArithVar (mCoordIdeal y) d) (k : K) :
    ∃ i, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«UpperNormalisation».«exists_coord_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_exists_coord_ne_zero_88ee2958017e
