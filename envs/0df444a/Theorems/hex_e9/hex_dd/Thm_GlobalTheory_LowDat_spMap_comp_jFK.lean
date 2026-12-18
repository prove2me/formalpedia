-- Prove2me | Theorems.hex_e9.hex_dd.Thm_GlobalTheory_LowDat_spMap_comp_jFK
-- name    : GlobalTheory.LowDat.spMap_comp_jFK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:18:03.167101+00:00
-- url     : https://prove2.me/theorems/e9dd807a-3d2e-5517-afa9-45cd4813f210
-- title:
--   Low Dat: sp Map comp j FK
-- statement:
--   The Low Dat construction uses the sp Map comp j FK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelPointsCompatOfTateIsometries.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelPointsCompatOfTateIsometries.lean#L24-L30

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateIsoGenericAbelianOfUniformisationStatement
import Definitions.hex_1b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoEvEqAtLcmLevelStatement
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphismStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_68.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsCompatOfTateIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowDat

theorem GlobalTheory.LowDat.spMap_comp_jFK {R : Type} [CommRing R] [IsDomain R] {F F' : Type} [Field F] [Algebra (FractionRing R) F]
    [Field F'] [Algebra (FractionRing R) F'] (σ : F →ₐ[FractionRing R] F') :
    spMap σ.toRingHom ≫ jFK (R := R) F = jFK (R := R) F' := by sorry
