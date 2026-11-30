-- Prove2me | Theorems.hex_de.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_fs_rho_ptEquiv_c79e9bf51b1e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_fs_rho_ptEquiv_c79e9bf51b1e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:17:13.036053+00:00
-- url     : https://prove2.me/theorems/de0fca5a-c826-560a-9a38-66cc31184e88
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree fs rho pt Equiv c79e9bf51b1e: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree fs rho pt Equiv c79e9bf51b1e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree fs rho pt Equiv c79e9bf51b1e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree fs rho pt Equiv c79e9bf51b1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L62-L66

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_fs_rho_ptEquiv_c79e9bf51b1e (D : ℕ) (w : Fin (D + 1) → ℂ) :
    (fsMetric (Ix (Fin (D + 1)))).ρ (ptEquiv D w) = Real.sqrt (sqN w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«fs_rho_ptEquiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_fs_rho_ptEquiv_c79e9bf51b1e
