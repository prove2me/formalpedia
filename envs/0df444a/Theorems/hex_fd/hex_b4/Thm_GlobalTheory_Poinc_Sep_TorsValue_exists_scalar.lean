-- Prove2me | Theorems.hex_fd.hex_b4.Thm_GlobalTheory_Poinc_Sep_TorsValue_exists_scalar
-- name    : GlobalTheory.Poinc.Sep.TorsValue.exists_scalar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:22:41.933322+00:00
-- url     : https://prove2.me/theorems/fdb41a15-af08-511d-a4b8-fc1d2aa1cc35
-- title:
--   Tors Value: exists scalar
-- statement:
--   The Tors Value construction uses the exists scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermsSeparationAlgebraicallyClosed.lean#L242-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermsSeparationAlgebraicallyClosed.lean#L242-L262

import Mathlib
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermsSeparationAlgebraicallyClosed
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_1d.hex_b1.Thm_GlobalTheory_CMSpreadCompare_exists_scalar
import Theorems.hex_fc.hex_10.Thm_GlobalTheory_CurveAdjoint_exists_scalar
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_47.hex_27.Thm_GlobalTheory_SimMult_exists_scalar
import Theorems.hex_f9.hex_90.Thm_GlobalTheory_ThetaFinOrd_exists_scalar
import Theorems.hex_16.hex_91.Thm_GlobalTheory_ThetaScalar_exists_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.TorsValue
open GlobalTheory.UT GlobalTheory.UT.SymFrame GlobalTheory.FieldBaseChange GlobalTheory.TorRef
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.Poinc.Sep.TorsValue.exists_scalar (θ : SecOver D.P.A.hom (LB.LinComb D.P.L (D.famφB 0) (DegPre.famε 1))) {K : Type} [CommRing K]
    (ev : V →+* K) (hθ : ThetaOne.OneBasisAt D ev (ThetaOne.pullTo D ev θ))
    (th : LB.Sec (LPow D.P.A D.P.L ((1 : ℕ) : ℤ) (Over.mk (spMap ev)))) :
    ∃ r : K, ∀ (x : Over.mk (spMap ev) ⟶ D.P.A) (z : (Over.mk (spMap ev)).left) (J), Good D.P.L z J →
      sval (φ := fun _ : Fin 1 => (snd (Over.mk (spMap ev)) D.P.A).left) (ε := fun _ => ((1 : ℕ) : ℤ)) th
        (ptSecT D.P.A x).left z J = kH ev z r * sval θ x.left z J := by sorry
