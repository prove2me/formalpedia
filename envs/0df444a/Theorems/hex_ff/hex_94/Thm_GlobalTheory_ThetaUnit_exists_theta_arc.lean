-- Prove2me | Theorems.hex_ff.hex_94.Thm_GlobalTheory_ThetaUnit_exists_theta_arc
-- name    : GlobalTheory.ThetaUnit.exists_theta_arc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:39:36.83016+00:00
-- url     : https://prove2.me/theorems/ff94b2d3-01d9-5b1b-aaa2-9b0428538d88
-- title:
--   Theta Unit: exists theta arc
-- statement:
--   The Theta Unit construction uses the exists theta arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L212-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L212-L261

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.ThetaUnit.exists_theta_arc (hG : GlobalFnsSt) (hS : SecBaseChangeSt) {Y : Model Xo c β} {O' : Type} [CommRing O']
    [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R) {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X}
    (W : ArcWit Y a I f u χ) (th : W.P.D.toPre.SecB 1 0)
    (hth : ∃ x, W.P.D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus th) :
    ∃ (σ : H0 W.P.U.LG.L 1) (fam : ∀ α, W.P.D.toPre.SecB 1 α), fam 0 = th ∧
      (∀ n, W.P.U.toUnifPre.ExpandsAt n 1 σ fam) ∧
      (∀ α, α ≠ 0 → ∃ r ∈ I, ∃ g : W.P.D.toPre.SecB 1 α,
        SecIsMul W.P.D.toPre.P.A.hom r (fam α) g) ∧
      (∀ (σ' : H0 W.P.U.LG.L 1) (fam' : ∀ α, W.P.D.toPre.SecB 1 α), fam' 0 = th →
        (∀ n, W.P.U.toUnifPre.ExpandsAt n 1 σ' fam') → σ' = σ) ∧
      (∀ s : H0 W.P.U.LG.L 1, ∃! r : R, SecIsMul W.t.G.hom r s σ) ∧
      (∀ (s : H0 W.P.U.LG.L 1) (r : R), SecIsMul W.t.G.hom r s σ →
        (IsUnit r ↔ NonzeroOnSpecial W.P.U s)) ∧
      (∃ w₂, IsRigIso W.m.cm W.P.U.LG Y.t.PP w₂) ∧
      ∀ w₂ : LB.Iso W.P.U.LG.L (Y.t.PP.L.pull W.m.φ), w₂.IsGen →
        (∀ (V : Y.X.Opens) (s : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j)), ⊤ ≤ χ ⁻¹ᵁ V →
          s ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ V) →
          (∃! r : R, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ) ∧
          ∀ r : R, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s r σ →
            (IsUnit r ↔ ∃ g j, Y.t.G.hom g = χ (closedPoint R) ∧
              g ∈ Y.t.G.left.basicOpen (s j))) ∧
        (PushInvertible Y.t.G Y.t.PP.L → (∃ V θ, ⊤ ≤ χ ⁻¹ᵁ V ∧ IsPushGen Y.t.G Y.t.PP.L V θ) ∧
          ∀ V θ, ⊤ ≤ χ ⁻¹ᵁ V → IsPushGen Y.t.G Y.t.PP.L V θ →
            ∃ r : Rˣ, PullsToMul W.t.G.hom W.m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) θ r.val σ) := by sorry
