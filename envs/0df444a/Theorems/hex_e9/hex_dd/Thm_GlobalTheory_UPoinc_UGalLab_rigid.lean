-- Prove2me | Theorems.hex_e9.hex_dd.Thm_GlobalTheory_UPoinc_UGalLab_rigid
-- name    : GlobalTheory.UPoinc.UGalLab.rigid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:17:46.523076+00:00
-- url     : https://prove2.me/theorems/e9dde046-e4f1-5ca4-bd11-6fbd5f9b6b5a
-- title:
--   UGal Lab: rigid
-- statement:
--   The UGal Lab construction uses the rigid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperUnitaryLevelGaloisActsOnLabels.lean#L86-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperUnitaryLevelGaloisActsOnLabels.lean#L86-L114

import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingGaloisTransportDeeperLevelStatement
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodFormAutomorphismUnitaryLabellingsStatement
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperUnitaryLevelGaloisActsOnLabels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.UGalLab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}

theorem GlobalTheory.UPoinc.UGalLab.rigid (hpq : 1 ≤ Dw.p + Dw.q) {X₁ : USetup C} (D : UDeep X₁) {p : ℕ} [Fact p.Prime] {z₁ : X₁.M.Z}
    (ct : UCTrait X₁ p z₁) (yy₁ : X₁.S.Gam →+ ModN (X₁.S.r * X₁.S.N) ct.T.P.D.toPre.X) (h₁ : UIsLab X₁ ct yy₁)
    (y : Sp (OO p) ⟶ D.X.M.Z) (h : y ≫ D.q = ct.y)
    (yy yy' : D.X.S.Gam →+ ModN (D.X.S.r * D.X.S.N) ct.T.P.D.toPre.X)
    (hl : UIsLab D.X (D.lift ct y h) yy) (hc : D.Compat yy₁ yy)
    (hl' : UIsLab D.X (D.lift ct y h) yy') (hc' : D.Compat yy₁ yy') : yy' = yy := by sorry
