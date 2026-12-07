-- Prove2me | Theorems.hex_e0.hex_40.Thm_GlobalTheory_ZH_CubeRootAut_hypS_eisensteinCurve
-- name    : GlobalTheory.ZH.CubeRootAut.hypS_eisensteinCurve
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:24.967002+00:00
-- url     : https://prove2.me/theorems/e04037f6-781c-5245-9a4a-a35e5f24dfa1
-- title:
--   Cube Root Aut: hyp S eisenstein Curve
-- statement:
--   The Cube Root Aut construction uses the hyp S eisenstein Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HypSEisensteinCurve.lean#L129-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HypSEisensteinCurve.lean#L129-L152

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CubeRootAut
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.WeierstrassCurve GlobalTheory.CMCurve GlobalTheory.AddLaw

theorem GlobalTheory.ZH.CubeRootAut.hypS_eisensteinCurve (hC : CubeSt) {R : Type} [CommRing R] [IsNoetherianRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) [(eisensteinCurve R).IsElliptic] :
    HypS (ellPolAV (eisensteinCurve R)).A (ellPolAV (eisensteinCurve R)).L := by sorry
