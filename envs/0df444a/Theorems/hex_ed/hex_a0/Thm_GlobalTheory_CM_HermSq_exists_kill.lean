-- Prove2me | Theorems.hex_ed.hex_a0.Thm_GlobalTheory_CM_HermSq_exists_kill
-- name    : GlobalTheory.CM.HermSq.exists_kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:35:42.748581+00:00
-- url     : https://prove2.me/theorems/eda08aee-7091-5668-b045-0ddc8ec99dd2
-- title:
--   Herm Sq: exists kill
-- statement:
--   The Herm Sq construction uses the exists kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean#L81-L102

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermSq
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (br : R →+* R)
variable {br}
variable (g : M → M →ₗ[R] R) (herm : ∀ x y, g x y = br (g y x))
variable (pos : ∀ x, x ≠ 0 → ∃ q : ℕ, 1 ≤ q ∧ g x x = q)
include herm pos

theorem GlobalTheory.CM.HermSq.exists_kill {κ : Type} (v : κ → M) (s : Finset κ) :
    ∃ (N : ℕ) (Z : M →ₗ[R] M), 1 ≤ N ∧ (∀ i ∈ s, Z (v i) = 0) ∧
      IsSumOfNorms br (fun x y => (N : R) * g y x - g (Z y) (Z x)) := by sorry
