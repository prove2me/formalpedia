-- Prove2me | Theorems.hex_db.hex_a0.Thm_UpperTheory_padic_coordinate_infimum
-- name    : UpperTheory.padic_coordinate_infimum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:48.414041+00:00
-- url     : https://prove2.me/theorems/dba04525-72c3-5beb-be15-9e55b49a0049
-- title:
--   Upper Theory: padic coordinate infimum
-- statement:
--   The Upper Theory construction uses the padic coordinate infimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PadicCoordinateInfimum.lean#L34-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PadicCoordinateInfimum.lean#L34-L74

import Mathlib
import Definitions.hex_57.hex_53.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicSpanCoordinateLattice
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_9d.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicCoordinateInfimum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad

theorem UpperTheory.padic_coordinate_infimum :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (g : ℕ) (j : K →+* ℂ_[p]) (L : Submodule (𝓞 K) (Fin g → K)) (S : Set (Fin g)) (q : Fin g), L.FG → (∃ v ∈ L, (∀ k, k ∉ S → v k = 0) ∧ v q ≠ 0) → sInf {r : ℝ | ∃ c : Fin g → ℂ_[p], c q ≠ 0 ∧ (∀ k, k ∉ S → c k = 0) ∧ (∃ (n : ℕ) (a : Fin n → ℂ_[p]) (v : Fin n → Fin g → K), (∀ m, ‖a m‖ ≤ 1) ∧ (∀ m, v m ∈ L) ∧ c = ∑ m, a m • fun i => j (v m i)) ∧ r = ‖c q‖⁻¹} = (sSup ((fun b => ‖j b‖) '' {b : K | ∃ v ∈ L, (∀ k, k ∉ S → v k = 0) ∧ b = v q}))⁻¹ := by sorry
