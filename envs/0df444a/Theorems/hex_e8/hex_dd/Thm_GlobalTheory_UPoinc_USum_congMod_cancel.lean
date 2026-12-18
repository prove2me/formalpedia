-- Prove2me | Theorems.hex_e8.hex_dd.Thm_GlobalTheory_UPoinc_USum_congMod_cancel
-- name    : GlobalTheory.UPoinc.USum.congMod_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:51:43.063872+00:00
-- url     : https://prove2.me/theorems/e8dd3535-ac24-5cd1-8d32-00bc72776678
-- title:
--   USum: cong Mod cancel
-- statement:
--   The USum construction uses the cong Mod cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThetaFourierClassSumsDeeperIntegral.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThetaFourierClassSumsDeeperIntegral.lean#L101-L106

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameOfUSame
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_c3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemValueEqRootMulThetaConstant
import Definitions.hex_56.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenNonemptyCrystallineTrait
import Definitions.hex_76.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernel
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsUnitaryClassicalTraitStatement
import Definitions.hex_f4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmetic
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_62.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNormsStatement
import Definitions.hex_bf.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisAutConjugateFieldPointsCoverStatement
import Definitions.hex_b1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThetaFourierClassSumsDeeperIntegral
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}

theorem GlobalTheory.UPoinc.USum.congMod_cancel {Y : Type} [AddCommGroup Y] [Module.Free ℤ Y] {M d L : ℕ} (hm : M = d * L) (hd : d ≠ 0) {x y : Y}
    (h : CongMod M (d • x) (d • y)) : CongMod L x y := by sorry
