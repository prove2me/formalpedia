-- Prove2me | Theorems.hex_ee.hex_43.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_coord_self
-- name    : GlobalTheory.CompanionTheory.HopfC.Wedge.coord_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:22:41.886291+00:00
-- url     : https://prove2.me/theorems/ee43ce99-59e5-5fd7-8c64-55959bf138e9
-- title:
--   Wedge: coord self
-- statement:
--   The Wedge construction uses the coord self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L144-L145

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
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
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
  {g : ℕ}

theorem GlobalTheory.CompanionTheory.HopfC.Wedge.coord_self (b : Module.Basis (Fin g) R (H 1)) (i : Fin g) : b.coord i (b i) = 1 := by sorry
