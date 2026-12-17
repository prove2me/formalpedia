-- Prove2me | Theorems.hex_fb.hex_74.Thm_GlobalTheory_T_quadratic_form_positive_near_compact
-- name    : GlobalTheory.T.quadratic_form_positive_near_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:05:07.941148+00:00
-- url     : https://prove2.me/theorems/fb74d1af-c748-5bbb-9d47-40a7c5b988fd
-- title:
--   T: quadratic form positive near compact
-- statement:
--   The T construction uses the quadratic form positive near compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticFormPositiveNearCompactStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticFormPositiveNearCompactStatement.lean#L13-L14

import Mathlib
import Definitions.hex_79.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticFormPositiveNearCompact
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_dc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocMapOfMem
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticFormPositiveNearCompactStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_form_positive_near_compact : ∀ (d : ℕ) (C U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (f : ReciprocityTheory.L2DbarEstimates.V d × ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (q : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d → ℝ), IsCompact C → IsOpen U → C ⊆ U → Continuous f → (∀ z ∈ C, f (z, 0) = z) → ContinuousOn (fun x : ReciprocityTheory.L2DbarEstimates.V d × ReciprocityTheory.L2DbarEstimates.V d => q x.1 x.2) (C ×ˢ Set.univ) → (∀ z ∈ C, ∀ (t : ℝ) η, q z (t • η) = t ^ 2 * q z η) → (∀ z ∈ C, ∀ η, η ≠ 0 → 0 < q z η) → ∃ ε, 0 < ε ∧ ∀ z ∈ C, ∀ η, q z η < ε → f (z, η) ∈ U := by sorry
