-- Prove2me | Theorems.hex_e3.hex_a6.Thm_P2M_GlobalTheory_LevelCarry_unitOn_zpow__e24b53bd8481
-- name    : P2M_GlobalTheory_LevelCarry_unitOn_zpow__e24b53bd8481
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:41:54.542579+00:00
-- url     : https://prove2.me/theorems/e3a6f1d0-623d-5550-8749-7bcc1c6d57b6
-- title:
--   P2 M Global Theory Level Carry unit On zpow  e24b53bd8481: P2 M Global Theory Level Carry unit On zpow  e24b53bd8481
-- statement:
--   The P2 M Global Theory Level Carry unit On zpow  e24b53bd8481 construction uses the P2 M Global Theory Level Carry unit On zpow  e24b53bd8481 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureBaseChangeLabelsTorsion.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureBaseChangeLabelsTorsion.lean#L18-L19

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_25.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureBaseChangeLabelsTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LevelCarry

theorem P2M_GlobalTheory_LevelCarry_unitOn_zpow__e24b53bd8481 {R : Type} [CommRing R] (u : Rˣ) (n : ℤ) : unitOn (u ^ n) = unitOn u ^ n := by sorry

alias «GlobalTheory».«LevelCarry».«unitOn_zpow'» := P2M_GlobalTheory_LevelCarry_unitOn_zpow__e24b53bd8481
