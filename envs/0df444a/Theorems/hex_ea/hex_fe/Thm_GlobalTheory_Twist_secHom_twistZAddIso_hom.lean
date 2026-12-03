-- Prove2me | Theorems.hex_ea.hex_fe.Thm_GlobalTheory_Twist_secHom_twistZAddIso_hom
-- name    : GlobalTheory.Twist.secHom_twistZAddIso_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:58:43.622231+00:00
-- url     : https://prove2.me/theorems/eafe907c-ad2f-4fc8-b7fb-cd668d51028f
-- title:
--   Twist: sec Hom twist ZAdd Iso hom
-- statement:
--   The Twist construction uses the sec Hom twist ZAdd Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L1526-L1534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L1526-L1534

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}
variable {n m m' k k' l : ℤ}

theorem GlobalTheory.Twist.secHom_twistZAddIso_hom (hL : L.IsLB) (σ : LB.Sec (lbZPow L m)) (h : n + m = k) :
    secHom (twistZ F L n) σ ≫ (twistZAddIso F hL h).hom = mulSecOfEq F σ h := by sorry
