-- Prove2me | Theorems.hex_e8.hex_a3.Thm_GlobalTheory_SymLiftMul_symLift_mul
-- name    : GlobalTheory.SymLiftMul.symLift_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:01.775862+00:00
-- url     : https://prove2.me/theorems/e8a378cf-0e9b-4968-82c9-b5c8f8ca0d26
-- title:
--   Sym Lift Mul: sym Lift mul
-- statement:
--   The Sym Lift Mul construction uses the sym Lift mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalSymLiftMulOdd.lean#L299-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalSymLiftMulOdd.lean#L299-L371

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}

theorem GlobalTheory.SymLiftMul.symLift_mul [IsCommMonObj A] (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {n : ℕ} (hn : Odd n)
    {a b : T ⟶ A} {Ua Ub Uab : ThetaGrp A L k T} {e : Γ(T.left, ⊤)ˣ} (ha : SymLift A L k n a Ua)
    (hb : SymLift A L k n b Ub) (hab : SymLift A L k n (a * b) Uab) (he : WeilIs A L k a b e) :
    ∃ r : Γ(T.left, ⊤)ˣ, r ^ 2 = e ∧ r ^ n = 1 ∧ ∀ s s₁ s₂ s₃ : LB.Sec (LPow A L k T), IsActOf A L k Ub s s₁ →
      IsActOf A L k Ua s₁ s₂ → IsActOf A L k Uab s s₃ → ∀ j, s₂.f j = liftFun A _ (r : Γ(T.left, ⊤)) * s₃.f j := by sorry
