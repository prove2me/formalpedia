-- Prove2me | Theorems.hex_f5.hex_2e.Thm_GlobalTheory_NefNumericsModel_riemannRoch_zero
-- name    : GlobalTheory.NefNumericsModel.riemannRoch_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:01:17.557597+00:00
-- url     : https://prove2.me/theorems/f52e3dde-7053-5654-999d-5044deeddc9b
-- title:
--   Nef Numerics Model: riemann Roch zero
-- statement:
--   The Nef Numerics Model construction uses the riemann Roch zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LbH0EqChiStructureModuleOfKrullDimZero.lean#L33-L44

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_68.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LbH0EqChiStructureModuleOfKrullDimZero_eee0851dcddfa887
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.NefNumericsModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]

theorem GlobalTheory.NefNumericsModel.riemannRoch_zero (hp : IsProjOver (strHom k X)) (hD : topologicalKrullDim X = (0 : ℕ))
    {L : LB X} (hL : L.IsLB) :
    (fun m : ℕ => (lbH0 k (lbPow L m) : ℝ) - (topSelfIntersection k L 0 : ℝ) * (m : ℝ) ^ 0 / (0 : ℕ).factorial)
      =O[atTop] fun m : ℕ => (m : ℝ) ^ (((0 : ℕ) : ℤ) - 1) := by sorry
