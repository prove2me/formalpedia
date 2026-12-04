-- Prove2me | Theorems.hex_dd.hex_72.Thm_GlobalTheory_Ex_StepInh_exists_theta
-- name    : GlobalTheory.Ex.StepInh.exists_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:40:58.209933+00:00
-- url     : https://prove2.me/theorems/dd7262c2-237e-5814-9058-7033367e6365
-- title:
--   Step Inh: exists theta
-- statement:
--   The Step Inh construction uses the exists theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/MemOfIsIntegralElem.lean#L219-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/MemOfIsIntegralElem.lean#L219-L235

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_fe.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidArc
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_3c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionTwistTsumNormGe
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumMapPowerSeriesMkFinsum
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObject
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MemOfIsIntegralElem
import Theorems.hex_e5.hex_29.Thm_GlobalTheory_BoxTheta_exists_theta
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_DescentPairing_exists_theta
import Theorems.hex_8e.hex_0d.Thm_GlobalTheory_KerPow_exists_theta
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_ThetaLarge_exists_theta
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_WeilCube_exists_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ToricData GlobalTheory.HostModel GlobalTheory.HostModel.ConjDual GlobalTheory.Ex.ValInh
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.StepInh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Geo.Tor.Level H}
  {k : Type} [Field k] {K : Type} [Field K] (i : PowerSeries k →+* K) {ζ r : ℕ → Kˣ}
  (hp : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n) (hr : ∀ n, 0 < n → (r n : K) ^ n = i PowerSeries.X)
include hp hr

theorem GlobalTheory.Ex.StepInh.exists_theta (m : ℕ) (x : HypLattice H) : ∃ v : K, 0 < m →
    (∀ S : ValuationSubring K, (∀ r, i r ∈ S) → v ∈ S) ∧
      ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] (gam : K →+* C),
        (∀ f, ‖gam (i f)‖ ≤ 1) → ‖gam (i PowerSeries.X)‖ < 1 → HasSum (fun χ => (thTerm l (Units.map gam.toMonoidHom (ζ (m ^ 2)))
          (Units.map gam.toMonoidHom (r (m ^ 2))) m x χ : C)) (gam v) := by sorry
