-- Prove2me | Theorems.hex_f2.hex_3c.Thm_GlobalTheory_UPoinc_DescentPow_exists_uCTrait_norm_eqAt
-- name    : GlobalTheory.UPoinc.DescentPow.exists_uCTrait_norm_eqAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:44:55.950849+00:00
-- url     : https://prove2.me/theorems/f23cb464-1aeb-5875-b683-079702ca0aa3
-- title:
--   Descent Pow: exists u CTrait norm eq At
-- statement:
--   The Descent Pow construction uses the exists u CTrait norm eq At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDescendingDivisorPower.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDescendingDivisorPower.lean#L28-L61

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_e5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApproxStatement
import Definitions.hex_3b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryApproxPoincareSeriesStatement
import Definitions.hex_29.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPointStatement
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmeticStatement
import Definitions.hex_96.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLocalEquationEqUniformiserPowClassicalPointStatement
import Definitions.hex_c0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfClassicalPointSameCentreStatement
import Definitions.hex_06.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationScaledMultiple
import Definitions.hex_b0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitOfClassicalPointStatement
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryApproxPoincareSeriesAtMulStatement
import Definitions.hex_0c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactificationGenericSubsetModuliStatement
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDescendingDivisorPower
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open GlobalTheory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.DescentPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {C : UCompact Xo c}

theorem GlobalTheory.UPoinc.DescentPow.exists_uCTrait_norm_eqAt (X₁ : USetup C) (Y : RatModel X₁.o₁ X₁.Ω₁) (πY : Y.Z ⟶ X₁.M.Z)
    (φ : InvFun (𝓞 E)) (ι : ℕ) (D : EffCartierData Y.Z)
    (hord : UValThru Xo c C.i (πY ≫ X₁.π) Set.univ φ D.idealSheaf ι)
    (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ Y.Z) (hy : Set.range (gPt p ≫ y ≫ πY ≫ X₁.π) ⊆ Set.range C.i)
    (z₁ : X₁.M.Z) (hz : πY (y (cPt p)) = z₁) :
    ∃ t : UCTrait X₁ p z₁, t.y = y ≫ πY ∧ ∀ f, EqAt Y D (y (cPt p)) f →
      ‖Y.val (gPt p ≫ y) f‖ = Real.exp (-(t.sc * (ι * φ.evalZ t.T.be))) := by sorry
