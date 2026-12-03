-- Prove2me | Theorems.hex_e0.hex_05.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_algHom_ratios_0ee073aeee11
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_algHom_ratios_0ee073aeee11
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:20.859053+00:00
-- url     : https://prove2.me/theorems/e0059b88-b3d6-5f7b-9ae4-58a7a6f741d4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists alg Hom ratios 0ee073aeee11: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists alg Hom ratios 0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists alg Hom ratios 0ee073aeee11 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists alg Hom ratios 0ee073aeee11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L175-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L175-L191

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_algHom_ratios_0ee073aeee11 {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) (ζ : Fin (D + 1) → ℂ) (hζ : ζ a ≠ 0) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun k => l k / l a) →ₐ[ℚ] ℂ,
      ∀ (k : Fin (D + 1)) (hk : l k / l a ∈ Algebra.adjoin ℚ (Set.range fun k => l k / l a)),
        φ ⟨l k / l a, hk⟩ = ζ k / ζ a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«exists_algHom_ratios» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_algHom_ratios_0ee073aeee11
