-- Prove2me | Theorems.hex_f3.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_prime_cut_f79f846146ab
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_prime_cut_f79f846146ab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:00.874608+00:00
-- url     : https://prove2.me/theorems/f3cd0a86-f2d7-5c49-b9e0-c8ce80f6fa77
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists prime cut f79f846146ab: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists prime cut f79f846146ab
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists prime cut f79f846146ab construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists prime cut f79f846146ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L225-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L225-L261

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_prime_cut_f79f846146ab {σ : Type} [Fintype σ] (M : Ideal (MvPolynomial σ ℂ)) [M.IsPrime] (d : ℕ) :
    ∀ (n : ℕ) (ℓ : Fin n → MvPolynomial σ ℂ) (V : Ideal (MvPolynomial σ ℂ)) (s : ℕ), V.IsPrime → V ≤ M →
      (∀ j, ℓ j ∈ M) → ringKrullDim (MvPolynomial σ ℂ ⧸ V) = (s : WithBot ℕ∞) → d + n ≤ s →
      ∃ W : Ideal (MvPolynomial σ ℂ), W.IsPrime ∧ V ≤ W ∧ (∀ j, ℓ j ∈ W) ∧
        ∃ t : ℕ, ringKrullDim (MvPolynomial σ ℂ ⧸ W) = (t : WithBot ℕ∞) ∧ d ≤ t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«exists_prime_cut» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_prime_cut_f79f846146ab
