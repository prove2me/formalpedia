-- Prove2me | Theorems.hex_e5.hex_9e.Thm_GlobalTheory_AV_GalPow_exists_pow_card_of_finset
-- name    : GlobalTheory.AV.GalPow.exists_pow_card_of_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:16:02.037295+00:00
-- url     : https://prove2.me/theorems/e59e602f-0e88-53df-92b6-43c007e4ee43
-- title:
--   Gal Pow: exists pow card of finset
-- statement:
--   The Gal Pow construction uses the exists pow card of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsFixedFrobeniusPower.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsFixedFrobeniusPower.lean#L15-L29

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_06.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetFixingPointLocallyFiniteType
import Definitions.hex_76.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.GalPow

theorem GlobalTheory.AV.GalPow.exists_pow_card_of_finset {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) (X : Finset L) :
    ∃ i : ℕ, ∀ x ∈ X, σ x = x ^ Fintype.card K ^ i := by sorry
