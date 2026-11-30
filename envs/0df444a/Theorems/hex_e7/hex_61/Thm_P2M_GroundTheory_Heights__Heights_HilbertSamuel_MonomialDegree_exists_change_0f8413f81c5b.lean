-- Prove2me | Theorems.hex_e7.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_exists_change_0f8413f81c5b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_exists_change_0f8413f81c5b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:07.785213+00:00
-- url     : https://prove2.me/theorems/e76160db-05a2-5c22-8523-1adb5bf38828
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree exists change 0f8413f81c5b: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree exists change 0f8413f81c5b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree exists change 0f8413f81c5b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree exists change 0f8413f81c5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L190-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L190-L233

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
variable {Ω : Type} [Field Ω] {D : ℕ}
variable [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_exists_change_0f8413f81c5b {x : Ix (Fin (D + 1)) → Ω} (hx : coordIdeal ℤ x = ⊥) {n : ℕ}
    {b' : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card → MvPolynomial (Ix (Fin (D + 1))) ℚ}
    (hb' : IsSecBasis x n b') :
    ∃ A : Matrix (Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card)
        (Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card) ℤ,
      (∀ k z, secFun (b' k) z = ∑ l, (A k l : ℂ) * secFun (monoForm D n l) z) ∧ A.det ^ 2 = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«exists_change» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_exists_change_0f8413f81c5b
