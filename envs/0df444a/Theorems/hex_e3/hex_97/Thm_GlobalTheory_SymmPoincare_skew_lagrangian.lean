-- Prove2me | Theorems.hex_e3.hex_97.Thm_GlobalTheory_SymmPoincare_skew_lagrangian
-- name    : GlobalTheory.SymmPoincare.skew_lagrangian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:03:53.275346+00:00
-- url     : https://prove2.me/theorems/e3970798-e454-5153-b9b3-1ca09b2cebab
-- title:
--   Symm Poincare: skew lagrangian
-- statement:
--   The Symm Poincare construction uses the skew lagrangian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfRankAtStalk.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfRankAtStalk.lean#L103-L118

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.CurveRootGeometry GlobalTheory.AbDatum GlobalTheory.ConjSeq
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymmPoincare
universe u

theorem GlobalTheory.SymmPoincare.skew_lagrangian : GlobalTheory.Published.AbelianDeRham → GlobalTheory.Published.ConjugateFiltration → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hK : (p : K) = 0) (A : Over (Sp K)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A), SmoothOfRelativeDimension g A.hom → ∀ P : LB (A ⊗ A).left, IsDual A A P → LBIso (swap P) P → ∀ (ψ : HdR A →ₗ[K] HdR A →ₗ[K] K) (β : primDR A →ₗ[K] HdR A), IsCorrForm (dp0 K) (𝟙 _) A A P ψ → (∀ s y, ψ (β s) y = y s) → Module.Finite K (primDR A) ∧ Function.Bijective β ∧ (∀ s w, β s w = - β w s) ∧ (∀ s, s ∈ PrimitiveSubmodule A ↔ ∀ w ∈ PrimitiveSubmodule A, β s w = 0) ∧ ∀ s, s ∈ conjDR p K hK A ↔ ∀ w ∈ conjDR p K hK A, β s w = 0 := by sorry
