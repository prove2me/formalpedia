-- Prove2me | Theorems.hex_e8.hex_58.Thm_GlobalTheory_LevelRatio_exists_expandsF
-- name    : GlobalTheory.LevelRatio.exists_expandsF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:28.085608+00:00
-- url     : https://prove2.me/theorems/e858a90a-4b9c-5596-97b2-3dcd013a59b3
-- title:
--   Level Ratio: exists expands F
-- statement:
--   The Level Ratio construction uses the exists expands F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPtsEquiv.lean#L32-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPtsEquiv.lean#L32-L89

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LevelRatio
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}

theorem GlobalTheory.LevelRatio.exists_expandsF (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R))))
    (hw : w.IsGen) : ∃ nu : (TFK (R := R) F ⟶ A.A) → A.L.ι → U.LG.L.ι → F,
      ∀ (σ : H0 U.LG.L k) (f : ∀ x, SecBMod D.toPre k x) (s : Fam D.toPre F k) (e : F),
        (∀ n, U.ExpandsAt n k σ f) → (∀ x, famComp D.toPre F k x s = e • resF D.toPre F k x (f x)) →
        ∃ t, U.ExpandsF F k w t s ∧ ∀ (z : TFK (R := R) F ⟶ A.A) (zG : Sp F ⟶ G.left) (i : A.L.ι) (j : U.LG.L.ι),
          z.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = zG → ⊤ ≤ z.left ⁻¹ᵁ A.L.U i →
          ⊤ ≤ zG ⁻¹ᵁ U.LG.L.U j → e * FormalValue.secVal (S := F) U σ zG j =
            nu z i j * valF (F := F) (ptSecT A.A z).left _ (t.f (fun _ => i)) := by sorry
