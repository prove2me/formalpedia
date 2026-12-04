-- Prove2me | Theorems.hex_f1.hex_71.Thm_GlobalTheory_CompanionTheory_LiftLat_gen_quo
-- name    : GlobalTheory.CompanionTheory.LiftLat.gen_quo
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:07:26.960308+00:00
-- url     : https://prove2.me/theorems/f17131f4-4bae-5e3e-b882-c242dbdbf50c
-- title:
--   Lift Lat: gen quo
-- statement:
--   The Lift Lat construction uses the gen quo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftPOfBounds.lean#L87-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftPOfBounds.lean#L87-L125

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.LiftLat.gen_quo (c : R) (a₀ br : IdF A) (ha₀ : ∀ T, a₀.S T = ⊤) (b : ℕ → IdF A) (hle : ∀ n T, br.S T ≤ (b n).S T)
    (hb : ∀ n T, (b (n + 1)).S T ≤ (b n).S T)
    (hmem : ∀ n T (x : A.obj T), x ∈ (b n).S T ↔ ∃ y : A.obj T, x - c ^ n • y ∈ br.S T)
    (htors : ∀ T (x : A.obj T), c • x ∈ br.S T → x ∈ br.S T) (j k : ℕ)
    (h1 : ∀ (x : CH.H (sq a₀ br) (j + 1)) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0)
    (h2 : ∀ x : CH.H (sq a₀ br) j, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0)
    (h3 : ∀ x : ℕ → CH.H (sq a₀ br) j, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) →
      ∃ z : CH.H (sq a₀ br) j, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y)
    (z : CH.H (sq a₀ br) j)
    (hz : ∀ n, (sqLe (a' := IdF.top A) (fun T => le_top) (hle n)).pull j z = 0) : c ^ k • z = 0 := by sorry
