-- Prove2me | Theorems.hex_e9.hex_03.Thm_GlobalTheory_ThetaTraceBC_isThetaTrace_iff_pull
-- name    : GlobalTheory.ThetaTraceBC.isThetaTrace_iff_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:04.801419+00:00
-- url     : https://prove2.me/theorems/e903205c-6e4f-58d1-9b33-69ff6ea4faaa
-- title:
--   Theta Trace BC: is Theta Trace iff pull
-- statement:
--   The Theta Trace BC construction uses the is Theta Trace iff pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaTraceBaseChangeIff.lean#L163-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaTraceBaseChangeIff.lean#L163-L211

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}

theorem GlobalTheory.ThetaTraceBC.isThetaTrace_iff_pull (hG : GlobalFnsSt) (hA : IsAbelianScheme A) [Flat σ.left] [Surjective σ.left]
    (hσ : (σ'.left : Y' ⟶ Y) = σ.left) (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left)
    (hrat : ∀ c' ∈ transKer A Ψ', ∃ c : Over.mk x ⟶ A, σ ≫ c = c') {p : ℕ}
    {s : LB.Sec (LPow A L.L 1 (Over.mk x))} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
    {u : LB.Sec (LPow A L.L 1 (Over.mk w))} {u' : LB.Sec (LPow A L.L 1 (Over.mk w'))}
    (hu : PullRel L.L 1 (σ ▷ A) s u) (hu' : PullRel L.L 1 (σ' ▷ A) s' u')
    (hβ : ∃ β, IsRigIso A L Ψ ((p : ℤ) ^ 2) β) (hs : ∃ s₁, IsMulPull A L p s s₁) :
    IsThetaTrace A L Ψ p s s' ↔ IsThetaTrace A L Ψ' p u u' := by sorry
