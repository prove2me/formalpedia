-- Prove2me | Theorems.hex_f9.hex_11.Thm_GlobalTheory_Mum_MulInt_fe_compat
-- name    : GlobalTheory.Mum.MulInt.fe_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:17:13.886601+00:00
-- url     : https://prove2.me/theorems/f911a137-5d20-5a2c-b48d-3ac674e5043d
-- title:
--   Mul Int: fe compat
-- statement:
--   The Mul Int construction uses the fe compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultiplicationPullbackIntegralFamilyOdd.lean#L231-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultiplicationPullbackIntegralFamilyOdd.lean#L231-L293

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_5f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultiplicationPullbackIntegralFamilyOdd
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.MulInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation GlobalTheory.FamPull
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)

theorem GlobalTheory.Mum.MulInt.fe_compat (hG : GlobalFnsSt) {F : Type} [Field F] [Algebra (FractionRing R) F] (m : ℕ) (χ mu : D.X)
    (u₁ : LB.Gen (LB.LinComb D.P.L (mulφB D m (χ + 1 • m • mu)) (mulεB 1 (m ^ 2)))) (hu₁ : u₁.IsGen)
    (u₂ : LB.Gen (LB.LinComb D.P.L (mulφB D m χ) (mulεB 1 (m ^ 2)))) (hu₂ : u₂.IsGen)
    (v₁ : ∀ (T : Over (Spec (CommRingCat.of R))) (z : T.left) (J), Good D.P.L z J →
        val u₁ (1 : T ⟶ D.P.A).left z J * rigV D z J = rigV D z J ^ (m ^ 2))
    (v₂ : ∀ (T : Over (Spec (CommRingCat.of R))) (σ : T ⟶ TF (R := R) F) (z : T.left) (J), Good D.P.L z J →
        val u₂ (cP D T mu).left z J * val (D.psi mu) (σ.left ≫ jFK (R := R) F) z J ^ (m ^ 2) *
            val (D.tau mu (m • χ)) (σ.left ≫ jFK (R := R) F) z J =
          val (D.psi (m • mu)) (σ.left ≫ jFK (R := R) F) z J * val (D.tau (m • mu) χ) (σ.left ≫ jFK (R := R) F) z J)
    {T : Over (Spec (CommRingCat.of R))} (ρ : T ⟶ DegPre.BF D F) {z : T.left} {J} (hJ : Good D.P.L z J) :
    feUnit D 1 (m • mu) χ ((ρ ≫ DegPre.prB D F) ^ m) z J
        (fun χ => val (D.psi χ) ((ρ ≫ fst _ _).left ≫ jFK (R := R) F) z J)
        (val D.rigK ((ρ ≫ fst _ _).left ≫ jFK (R := R) F) z J) * val u₁ (ρ ≫ DegPre.prB D F).left z J =
      val u₂ ((ρ ≫ DegPre.prB D F) * cP D T mu).left z J * feUnit D (m ^ 2) mu (m • χ) (ρ ≫ DegPre.prB D F) z J
        (fun χ => val (D.psi χ) ((ρ ≫ fst _ _).left ≫ jFK (R := R) F) z J)
        (val D.rigK ((ρ ≫ fst _ _).left ≫ jFK (R := R) F) z J) := by sorry
