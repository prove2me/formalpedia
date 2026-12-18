-- Prove2me | Theorems.hex_e0.hex_28.Thm_GlobalTheory_UPoinc_DescentPow_exists_idealSheaf_comap_uValThru
-- name    : GlobalTheory.UPoinc.DescentPow.exists_idealSheaf_comap_uValThru
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:42:37.014683+00:00
-- url     : https://prove2.me/theorems/e028a142-1526-55c2-8d1f-bf9702e56ebe
-- title:
--   Descent Pow: exists ideal Sheaf comap u Val Thru
-- statement:
--   The Descent Pow construction uses the exists ideal Sheaf comap u Val Thru property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDescendingDivisorPower.lean#L73-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDescendingDivisorPower.lean#L73-L163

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
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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

theorem GlobalTheory.UPoinc.DescentPow.exists_idealSheaf_comap_uValThru : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ φ : InvFun (𝓞 E), IsPolFan H.bar (min Dw.p Dw.q) φ → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (X₁ : USetup C) (ι : ℕ) (Y : RatModel X₁.o₁ X₁.Ω₁) (πY : Y.Z ⟶ X₁.M.Z) (D : GlobalTheory.EffCartierData Y.Z), 1 ≤ ι → X₁.M.IsHom Y (AlgHom.id X₁.o₁ X₁.Ω₁) πY → IsProper πY → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Y.Z → (∀ y ∈ D.idealSheaf.support, X₁.π (πY y) ∉ Set.range C.i) → UValThru Xo c C.i (πY ≫ X₁.π) Set.univ φ D.idealSheaf ι → ∃ (ι' : ℕ) (J₁ : X₁.M.Z.IdealSheafData), 1 ≤ ι' ∧ (∀ y ∈ (J₁.comap πY).support, X₁.π (πY y) ∉ Set.range C.i) ∧ UValThru Xo c C.i (πY ≫ X₁.π) Set.univ φ (J₁.comap πY) ι' := by sorry
