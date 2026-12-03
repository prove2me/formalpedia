-- Prove2me | Theorems.hex_dd.hex_8d.Thm_GlobalTheory_GoodPol_unit_eq_one
-- name    : GlobalTheory.GoodPol.unit_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:25:17.485154+00:00
-- url     : https://prove2.me/theorems/dd8dd657-f19f-5c20-a750-c62a3e871aa4
-- title:
--   Good Pol: unit eq one
-- statement:
--   The Good Pol construction uses the unit eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfTriv.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfTriv.lean#L30-L42

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RatioTranslate
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_a1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfTriv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GoodPol

theorem GlobalTheory.GoodPol.unit_eq_one {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {n : ℕ} (hn : IsUnit (n : Γ(Sp O, ⊤)))
    {z : Γ(Sp O, ⊤)ˣ} (hz : z ^ n = 1)
    (h : Units.map (spMap (IsLocalRing.residue O)).appTop.hom.toMonoidHom z = 1) : z = 1 := by sorry
