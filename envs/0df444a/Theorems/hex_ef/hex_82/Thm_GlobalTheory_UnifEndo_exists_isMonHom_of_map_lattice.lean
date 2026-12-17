-- Prove2me | Theorems.hex_ef.hex_82.Thm_GlobalTheory_UnifEndo_exists_isMonHom_of_map_lattice
-- name    : GlobalTheory.UnifEndo.exists_isMonHom_of_map_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:19:17.075486+00:00
-- url     : https://prove2.me/theorems/ef828b79-1d81-5c6d-baef-0d14a40ca4aa
-- title:
--   Unif Endo: exists is Mon Hom of map lattice
-- statement:
--   The Unif Endo construction uses the exists is Mon Hom of map lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEndomorphismOfLatticePreservingLinear.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEndomorphismOfLatticePreservingLinear.lean#L12-L16

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_8f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfHolUnif
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndomorphismOfLatticePreservingLinear
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_33.hex_b2.Thm_GlobalTheory_HolUnifEnd_exists_isMonHom_of_map_lattice
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_7e.hex_5a.Thm_GlobalTheory_RealMult_Obj_exists_isMonHom_of_map_lattice
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_exists_isMonHom_of_map_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.UnifEndo

theorem GlobalTheory.UnifEndo.exists_isMonHom_of_map_lattice : ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (g : ℕ) (u : HolUnif A L g)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ l ∈ u.Λ, F l ∈ u.Λ) → ∃ f : A ⟶ A, IsMonHom f ∧ ∀ z, u.ex (F z) = u.ex z ≫ f := by sorry
