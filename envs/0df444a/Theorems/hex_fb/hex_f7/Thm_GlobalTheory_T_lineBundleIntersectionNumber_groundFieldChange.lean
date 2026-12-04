-- Prove2me | Theorems.hex_fb.hex_f7.Thm_GlobalTheory_T_lineBundleIntersectionNumber_groundFieldChange
-- name    : GlobalTheory.T.lineBundleIntersectionNumber_groundFieldChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:19:40.812193+00:00
-- url     : https://prove2.me/theorems/fbf7c9dc-c55b-5050-954d-151fc3c2968d
-- title:
--   T: line Bundle Intersection Number ground Field Change
-- statement:
--   The T construction uses the line Bundle Intersection Number ground Field Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LineBundleIntersectionNumberGroundFieldChangeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LineBundleIntersectionNumberGroundFieldChangeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_de.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineBundleIntersectionNumberGroundFieldChange
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_35.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineBundleIntersectionNumberGroundFieldChangeStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lineBundleIntersectionNumber_groundFieldChange : ∀ (κ κ' : Type) [Field κ] [Field κ'] [Algebra κ κ'] (Z : Scheme.{0}) [Algebra κ' Γ(Z, ⊤)] [Algebra κ Γ(Z, ⊤)] [IsScalarTower κ κ' Γ(Z, ⊤)] (G : Z.Modules) {ι : Type} [Fintype ι] (L : ι → LB Z), interNum κ G L = (Module.finrank κ κ' : ℤ) * interNum κ' G L := by sorry
