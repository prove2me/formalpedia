-- Prove2me | Theorems.hex_e6.hex_56.Thm_GlobalTheory_Published_ArithHilbertSamuel_of_triv
-- name    : GlobalTheory.Published.ArithHilbertSamuel.of_triv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:40:55.02833+00:00
-- url     : https://prove2.me/theorems/e6568a04-beff-5b0b-bff2-28808fa49938
-- title:
--   Arith Hilbert Samuel: of triv
-- statement:
--   The Arith Hilbert Samuel construction uses the of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SmallSecTensTriv.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SmallSecTensTriv.lean#L65-L75

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.ArithHilbertSamuel
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ}
variable [IsIntegral X] {L : HermLB p} {a : ℝ}

theorem GlobalTheory.Published.ArithHilbertSamuel.of_triv (h : ArithHilbertSamuel) (hX : IsArithVar p D) (hL : L.IsNef D) (ha : L.IsSelfInter a) :
    (∀ᶠ m : ℕ in atTop, (L.pow m).smallSec.Finite) ∧
      (fun m : ℕ => Real.log ((L.pow m).smallSec.ncard : ℝ) -
          a / ((D + 1).factorial : ℝ) * (m : ℝ) ^ (D + 1)) =o[atTop] fun m : ℕ => (m : ℝ) ^ (D + 1) := by sorry
