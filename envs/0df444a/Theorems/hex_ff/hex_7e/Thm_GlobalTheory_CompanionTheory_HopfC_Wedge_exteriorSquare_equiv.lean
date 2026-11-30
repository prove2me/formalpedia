-- Prove2me | Theorems.hex_ff.hex_7e.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_exteriorSquare_equiv
-- name    : GlobalTheory.CompanionTheory.HopfC.Wedge.exteriorSquare_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:38.291125+00:00
-- url     : https://prove2.me/theorems/ff7e4679-6a48-5675-8aaa-21d9e5ed42cc
-- title:
--   Wedge: exterior Square equiv
-- statement:
--   The Wedge construction uses the exterior Square equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L212-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L212-L279

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge

theorem GlobalTheory.CompanionTheory.HopfC.Wedge.exteriorSquare_equiv {R : Type} [CommRing R] (H : ℕ → Type) [∀ n, AddCommGroup (H n)]
    [∀ n, Module R (H n)] (g : ℕ) (b : Module.Basis (Fin g) R (H 1)) (one : H 0)
    (L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1))
    (D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n) (τ : ∀ n, H n →ₗ[R] H n)
    (hone : ∀ r : R, r • one = 0 → r = 0) (hL0 : ∀ x, L 0 x one = x)
    (hD0 : ∀ l x, D 0 l x = l x • one)
    (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    (hτ : ∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z))
    (hτ1 : ∀ x, τ 1 x = x) (hτ2 : ∀ y, τ 2 y = y) (hS : Subsingleton (H (g + 2))) :
    ∃ e : ⋀[R]^2 (H 1) ≃ₗ[R] H 2, ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = L 1 a b := by sorry
