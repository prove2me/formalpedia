-- Prove2me | Theorems.hex_dd.hex_83.Thm_GlobalTheory_T_ample_on_generic_fibre_of_semipositive
-- name    : GlobalTheory.T.ample_on_generic_fibre_of_semipositive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:22:07.005098+00:00
-- url     : https://prove2.me/theorems/dd832c1f-8507-53c0-a56f-1fa25c8e84e6
-- title:
--   T: ample on generic fibre of semipositive
-- statement:
--   The T construction uses the ample on generic fibre of semipositive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AmpleOnGenericFibreOfSemipositiveStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AmpleOnGenericFibreOfSemipositiveStatement.lean#L12-L13

import Mathlib
import Definitions.hex_8c.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AmpleOnGenericFibreOfSemipositive
import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_7b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AmpleOnGenericFibreOfSemipositiveStatement
import Theorems.hex_51.hex_75.Thm_GlobalTheory_CompanionTheory_Relay_ample_on_generic_fibre_of_semipositive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ample_on_generic_fibre_of_semipositive : PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J)) (N A : HermLine J) (a' : K → ℤ) (m p : ℕ), IsSemipositiveH P N → IsSmoothHerm A → (∀ k, 0 < a' k) → 1 ≤ m → 1 ≤ p → (m : ℤ) • A.a = N.a + (p : ℤ) • a' → AmpleOnGenericFibre P A := by sorry
