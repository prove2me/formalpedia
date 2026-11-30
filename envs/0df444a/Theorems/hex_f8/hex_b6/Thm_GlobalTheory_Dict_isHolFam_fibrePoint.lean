-- Prove2me | Theorems.hex_f8.hex_b6.Thm_GlobalTheory_Dict_isHolFam_fibrePoint
-- name    : GlobalTheory.Dict.isHolFam_fibrePoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:54:20.840652+00:00
-- url     : https://prove2.me/theorems/f8b65d3d-5cde-5ca7-aab0-021a238aae81
-- title:
--   Dict: is Hol Fam fibre Point
-- statement:
--   The Dict construction uses the is Hol Fam fibre Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ReadsExistsUniqueTheta.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ReadsExistsUniqueTheta.lean#L19-L36

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_ef.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_VtFrRdA
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadsExistsUniqueTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.Dict

theorem GlobalTheory.Dict.isHolFam_fibrePoint {S : Scheme.{0}} (G : Over S) [GrpObj G] {x0 : Sp ℂ ⟶ S} {g : ℕ}
    (ex : (Fin g → ℂ) → (Over.mk x0 ⟶ G)) (hol : IsHolTo Set.univ (fun z => (ex z).left)) :
    IsHolFam (fun z => (vtfQ G (ex z)).left) := by sorry
