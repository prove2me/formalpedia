-- Prove2me | Theorems.hex_e2.hex_96.Thm_GlobalTheory_T_contraction_lowering_derivation_formula
-- name    : GlobalTheory.T.contraction_lowering_derivation_formula
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:20:43.678695+00:00
-- url     : https://prove2.me/theorems/e2963ba0-7559-5aaa-8b41-143756922212
-- title:
--   T: contraction lowering derivation formula
-- statement:
--   The T construction uses the contraction lowering derivation formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormulaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormulaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_ab.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormulaStatement
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contraction_lowering_derivation_formula : ∀ {R : Type} [CommRing R] (H : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] (g : ℕ) (_ : Module.Basis (Fin g) R (H 1)) (one : H 0) (L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)) (D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n) (τ : ∀ n, H n →ₗ[R] H n), (∀ r : R, r • one = 0 → r = 0) → (∀ x, L 0 x one = x) → (∀ l x, D 0 l x = l x • one) → (∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z)) → (∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z)) → (∀ x, τ 1 x = x) → (∀ y, τ 2 y = y) → Subsingleton (H (g + 2)) → ∃ e : ⋀[R]^2 (H 1) ≃ₗ[R] H 2, ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = L 1 a b := by sorry
