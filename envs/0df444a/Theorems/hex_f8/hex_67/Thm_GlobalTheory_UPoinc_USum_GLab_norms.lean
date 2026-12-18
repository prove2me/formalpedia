-- Prove2me | Theorems.hex_f8.hex_67.Thm_GlobalTheory_UPoinc_USum_GLab_norms
-- name    : GlobalTheory.UPoinc.USum.GLab.norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:40.662732+00:00
-- url     : https://prove2.me/theorems/f867e509-f8d7-5440-bb42-6ad36214ac4a
-- title:
--   GLab: norms
-- statement:
--   The GLab construction uses the norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameOfUSame.lean#L150-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameOfUSame.lean#L150-L254

import Mathlib
import Definitions.hex_52.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapInverseNatCast
import Definitions.hex_eb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsoOfTwoPadicAlgClUniformisationsStatement
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVector
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsion
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Definitions.hex_cb.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartAttainsBoundUniqueShortestVectorStatement
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameOfUSame
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc IsLocalRing
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {p : ℕ}
  [Fact p.Prime] {Y : Type} [AddCommGroup Y] {q : Y → ℝ}

theorem GlobalTheory.UPoinc.USum.GLab.norms [ArithBase o Ω] (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z) {y : Sp (OO p) ⟶ M.Z} {z : M.Z}
    (hz : y (cPt p) = z) {d : S.Gam} (hd : M.Div S.th d z) {yy : S.Gam →+ ModN (S.r * S.N) Y}
    (h : GLab ρ M q (gPt p ≫ y) yy) {m : ℕ} (hm : S.N = m ^ 2) {a : S.Gam} {ν : Y} (ha : yy a = QuotientAddGroup.mk ν) :
    ((∀ χ, CongMod m χ ν → q ν ≤ q χ) → ∀ h ∈ yy.ker, ∀ (ξ : Ω) (n : ℕ), 0 < n → ξ ^ n = 1 →
      ‖M.val (gPt p ≫ y) (ξ * (partV S yy.ker ρ.i₀ (m • a) h / S.th d))‖ ≤ Real.exp (-q ν)) ∧
    ((∀ χ, CongMod m χ ν → χ ≠ ν → q ν < q χ) → ∀ k, 2 ≤ k → k ∣ m → ∃ h ∈ yy.ker, k • m • h = 0 ∧
      ∀ (ξ : Ω) (n : ℕ), 0 < n → ξ ^ n = 1 →
        ‖M.val (gPt p ≫ y) (ξ * (partV S yy.ker ρ.i₀ (m • a) h / S.th d))‖ = Real.exp (-q ν)) := by sorry
