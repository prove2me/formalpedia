-- Prove2me | Theorems.hex_ea.hex_99.Thm_P2M_GlobalTheory_HSNef_FsTop_regAt_mul__eede70c8cc5d
-- name    : P2M_GlobalTheory_HSNef_FsTop_regAt_mul__eede70c8cc5d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:12.923656+00:00
-- url     : https://prove2.me/theorems/ea997184-eff7-5372-8dfc-8db1148bd2f6
-- title:
--   P2 M Global Theory HSNef Fs Top reg At mul  eede70c8cc5d: P2 M Global Theory HSNef Fs Top reg At mul  eede70c8cc5d
-- statement:
--   The P2 M Global Theory HSNef Fs Top reg At mul  eede70c8cc5d construction uses the P2 M Global Theory HSNef Fs Top reg At mul  eede70c8cc5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyLeShiftOfSmallSections.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyLeShiftOfSmallSections.lean#L14-L17

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLBLeBySmallSectionIffLocalQuotientsStatement
import Definitions.hex_f3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyLeShiftOfSmallSections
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
open GlobalTheory GlobalTheory.HSNef GlobalTheory.HSNef.FsTop
variable {X : Scheme.{0}} [IsIntegral X]

theorem P2M_GlobalTheory_HSNef_FsTop_regAt_mul__eede70c8cc5d {x : X} {a b : X.functionField} (ha : RegAt x a) (hb : RegAt x b) : RegAt x (a * b) := by sorry

alias «GlobalTheory».«HSNef».«FsTop».«regAt_mul'» := P2M_GlobalTheory_HSNef_FsTop_regAt_mul__eede70c8cc5d
