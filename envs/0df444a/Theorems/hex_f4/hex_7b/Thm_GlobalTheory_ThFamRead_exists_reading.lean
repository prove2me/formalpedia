-- Prove2me | Theorems.hex_f4.hex_7b.Thm_GlobalTheory_ThFamRead_exists_reading
-- name    : GlobalTheory.ThFamRead.exists_reading
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:30:05.576815+00:00
-- url     : https://prove2.me/theorems/f47b56c1-f375-537d-bcef-8ea8709a3d47
-- title:
--   Th Fam Read: exists reading
-- statement:
--   The Th Fam Read construction uses the exists reading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicIntegralReadingOfTrivialisations.lean#L256-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicIntegralReadingOfTrivialisations.lean#L256-L261

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_32.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtR
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_d2.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicIntegralReadingOfTrivialisations
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.ThFamRead

theorem GlobalTheory.ThFamRead.exists_reading : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)), ∃ κ : D.toPre.X → (FractionRing R)ˣ, GlobalTheory.ThFam.Reads D.toPre κ ∧ (∀ a, ∃ u : Rˣ, ((κ (-a) : (FractionRing R)ˣ) : FractionRing R) = (κ a : FractionRing R) * algebraMap R (FractionRing R) (u : R)) ∧ (∀ a a' b, ∃ u : Rˣ, ((κ (a + a' + b) * κ a * κ a' * κ b : (FractionRing R)ˣ) : FractionRing R) = ((κ (a + a') * κ (a + b) * κ (a' + b) : (FractionRing R)ˣ) : FractionRing R) * algebraMap R (FractionRing R) (u : R)) ∧ (∀ a, a ≠ 0 → ∃ s ∈ maximalIdeal R, (κ a : FractionRing R) = algebraMap R (FractionRing R) s) ∧ ∀ n : ℕ, {a | ¬ ∃ s ∈ maximalIdeal R ^ n, (κ a : FractionRing R) = algebraMap R (FractionRing R) s}.Finite := by sorry
