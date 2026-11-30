-- Prove2me | Theorems.hex_f9.hex_f5.Thm_GlobalTheory_CompanionTheory_HopfC_bv_congr
-- name    : GlobalTheory.CompanionTheory.HopfC.bv_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:23:55.741266+00:00
-- url     : https://prove2.me/theorems/f9f50cb0-a51a-4098-a868-de093ad4006f
-- title:
--   Hopf C: bv congr
-- statement:
--   The Hopf C construction uses the bv congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L368-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L368-L370

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}

theorem GlobalTheory.CompanionTheory.HopfC.bv_congr {N p q : ℕ} {ρ₁ ρ₁' : Fin (N + 1) →o Fin (p + 1)} {ρ₂ ρ₂' : Fin (N + 1) →o Fin (q + 1)}
    (h₁ : ∀ i, ρ₁ i = ρ₁' i) (h₂ : ∀ i, ρ₂ i = ρ₂' i) (w : Cn (box F) N) : bv F ρ₁ ρ₂ w = bv F ρ₁' ρ₂' w := by sorry
