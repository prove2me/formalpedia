-- Prove2me | Theorems.hex_e4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_comp_ptEquiv_b1c0bee23adb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_comp_ptEquiv_b1c0bee23adb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:17:12.19582+00:00
-- url     : https://prove2.me/theorems/e4fef294-c672-5234-b513-b76736ddf936
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree comp pt Equiv b1c0bee23adb: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree comp pt Equiv b1c0bee23adb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree comp pt Equiv b1c0bee23adb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree comp pt Equiv b1c0bee23adb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L35-L36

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_comp_ptEquiv_b1c0bee23adb (D : ℕ) (w : Fin (D + 1) → ℂ) : ptEquiv D w ∘ blockEquiv D = w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«comp_ptEquiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_comp_ptEquiv_b1c0bee23adb
