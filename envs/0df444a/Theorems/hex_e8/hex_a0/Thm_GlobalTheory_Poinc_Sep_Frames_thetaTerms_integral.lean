-- Prove2me | Theorems.hex_e8.hex_a0.Thm_GlobalTheory_Poinc_Sep_Frames_thetaTerms_integral
-- name    : GlobalTheory.Poinc.Sep.Frames.thetaTerms_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:57:13.152113+00:00
-- url     : https://prove2.me/theorems/e8a019ef-d41f-53fe-b581-35a802a33c74
-- title:
--   Frames: theta Terms integral
-- statement:
--   The Frames construction uses the theta Terms integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L346-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L346-L370

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V]

theorem GlobalTheory.Poinc.Sep.Frames.thetaTerms_integral [IsNoetherianRing V] [IsIntegrallyClosed V] (D : DegPre V) {N₁ : ℕ} (hN : 1 ≤ N₁)
    {X C : Type} [AddCommGroup X] (e : X ≃+ D.X) (T : X → C → V) (hT : IsThetaTerms D N₁ e T) :
    ∃ (th : Fam D (FractionRing V) 1) (g : C → GtPtF D (FractionRing V)) (b : C → (𝟙_ (Over (Sp V)) ⟶ D.P.A))
      (w : ∀ c, Frm D (FractionRing V) 1 (g c).b),
      (∀ c, (g c).b = toUnit _ ≫ b c) ∧ (∀ c, ∃ o, GtPtF.IsNsmul N₁ (g c) o ∧ o.IsZero) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ Sp V) (p : Over.mk x ⟶ D.P.A), p ^ N₁ = 1 →
        ∃ c, p = toUnit _ ≫ b c) ∧
      (∀ c, (w c).IsGen ∧ ∀ κ : LB.Gen (kapLB D (𝟙 D.P.A ^ N₁) (N₁ ^ 2) 1), Normd κ → ∀ z J, Good D.P.L z J →
        val (w c) (𝟙 _) z J ^ (N₁ ^ 2) * val κ (g c).b.left z J = 1) ∧
      (∀ mu c, IsCoef 1 (g c) (w c) (e mu) (th.s (e mu)) (algebraMap V (FractionRing V) (T mu c))) ∧
      (∃ c, T 0 c = 1) ∧
      (∀ c, b c ^ N₁ = 1) ∧
      (∀ c (t : LB.Gen (LB.LinComb D.P.L ![(η[D.P.A]).left, (b c).left] (DegPre.lineε 1))), t.IsGen →
        ∃ u : Vˣ, ∀ z J, Good D.P.L z J → (val (w c) (𝟙 _) z J).val =
          cst (FractionRing V) z (algebraMap V (FractionRing V) u) *
            (val t (toUnit (TF (R := V) (FractionRing V))).left z J).val) ∧
      (∀ c (χ : D.X) (t : LB.Gen (LB.LinComb D.P.L
          ![(D.c χ * b c).left, (D.c χ).left, (b c).left, (η[D.P.A]).left] DegPre.gtε)), t.IsGen →
        ∃ u : Vˣ, ∀ z J, Good D.P.L z J → (val ((g c).s χ) (𝟙 _) z J).val =
          cst (FractionRing V) z (algebraMap V (FractionRing V) u) *
            (val t (toUnit (TF (R := V) (FractionRing V))).left z J).val) := by sorry
