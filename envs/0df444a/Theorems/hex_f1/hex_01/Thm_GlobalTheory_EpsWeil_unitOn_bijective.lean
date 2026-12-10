-- Prove2me | Theorems.hex_f1.hex_01.Thm_GlobalTheory_EpsWeil_unitOn_bijective
-- name    : GlobalTheory.EpsWeil.unitOn_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:51:48.233623+00:00
-- url     : https://prove2.me/theorems/f10105f5-291e-587b-a2d1-75976afba089
-- title:
--   Eps Weil: unit On bijective
-- statement:
--   The Eps Weil construction uses the unit On bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsUniquePairsToTower.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsUniquePairsToTower.lean#L88-L89

import Mathlib
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsGenThetaOfIsAbelianScheme
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_Ex_Specialise_unitOn_bijective
import Theorems.hex_06.hex_62.Thm_GlobalTheory_HeckePoint_unitOn_bijective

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent unitOn)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta)
open ReciprocityTheory.ChartRestriction.G.Out (WeilIs)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.EpsWeil
variable {R : Type} [CommRing R] (D : Type) [CommRing D] [Algebra R D]
variable {D} {A B : Over (Sp R)} [GrpObj A] [GrpObj B]

theorem GlobalTheory.EpsWeil.unitOn_bijective : Function.Bijective (unitOn (R := D)) := by sorry
