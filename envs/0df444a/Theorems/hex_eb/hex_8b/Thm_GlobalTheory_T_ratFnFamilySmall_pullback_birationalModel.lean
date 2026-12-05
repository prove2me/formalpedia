-- Prove2me | Theorems.hex_eb.hex_8b.Thm_GlobalTheory_T_ratFnFamilySmall_pullback_birationalModel
-- name    : GlobalTheory.T.ratFnFamilySmall_pullback_birationalModel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:44:17.75271+00:00
-- url     : https://prove2.me/theorems/eb8b9831-d52d-58a6-9198-40536f7fe0df
-- title:
--   T: rat Fn Family Small pullback birational Model
-- statement:
--   The T construction uses the rat Fn Family Small pullback birational Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFnFamilySmallPullbackBirationalModelStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFnFamilySmallPullbackBirationalModelStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFnFamilySmallPullbackBirationalModel
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_52.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFnFamilySmallPullbackBirationalModelStatement
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ratFnFamilySmall_pullback_birationalModel : ∀ (k : Type) [CommRing k] (X Y : Scheme.{0}) [IsIntegral X] [IsIntegral Y] (p : X ⟶ Sp k) (q : Y ⟶ Sp k) (π : Y ⟶ X) (hπ : π ≫ p = q) (φ : X.functionField →+* Y.functionField), IsModel π φ → ∀ (B : HermLB p) (J : Type) (f : J → X.functionField) (w : J → ℝ), SmallFam B f w → SmallFam (B.pull π hπ) (fun j => φ (f j)) w := by sorry
