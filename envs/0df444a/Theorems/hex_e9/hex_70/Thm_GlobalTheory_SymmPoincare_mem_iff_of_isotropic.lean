-- Prove2me | Theorems.hex_e9.hex_70.Thm_GlobalTheory_SymmPoincare_mem_iff_of_isotropic
-- name    : GlobalTheory.SymmPoincare.mem_iff_of_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:36:52.604508+00:00
-- url     : https://prove2.me/theorems/e9707277-9bb4-5090-9d88-397b4294ca53
-- title:
--   Symm Poincare: mem iff of isotropic
-- statement:
--   The Symm Poincare construction uses the mem iff of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfRankAtStalk.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfRankAtStalk.lean#L33-L51

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso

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
variable {K : Type} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  {ψ : Module.Dual K V →ₗ[K] Module.Dual K V →ₗ[K] K} {β : V →ₗ[K] Module.Dual K V}

theorem GlobalTheory.SymmPoincare.mem_iff_of_isotropic [Module.Finite K V] (h : ∀ s y, ψ (β s) y = y s) (F : Submodule K V)
    (hF : Module.finrank K V = 2 * Module.finrank K F)
    (iso : ∀ x ∈ F.dualAnnihilator, ∀ y ∈ F.dualAnnihilator, ψ x y = 0) (s : V) :
    s ∈ F ↔ ∀ w ∈ F, β s w = 0 := by sorry
