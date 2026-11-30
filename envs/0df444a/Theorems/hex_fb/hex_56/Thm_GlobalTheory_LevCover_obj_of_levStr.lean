-- Prove2me | Theorems.hex_fb.hex_56.Thm_GlobalTheory_LevCover_obj_of_levStr
-- name    : GlobalTheory.LevCover.obj_of_levStr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:03.174917+00:00
-- url     : https://prove2.me/theorems/fb56edb3-0605-54a0-86bd-3c16cf5ed17b
-- title:
--   Lev Cover: obj of lev Str
-- statement:
--   The Lev Cover construction uses the obj of lev Str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelCoverField.lean#L83-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelCoverField.lean#L83-L132

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fe.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsInducedLocus
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
  {l l₂ : Level H} {B : Type} [CommRing B] {b : Base l B} {b₂ : Base l₂ B} {s : S ⟶ Sp B}

theorem GlobalTheory.LevCover.obj_of_levStr (o : Obj D l b s) (hρ : b.ρ = b₂.ρ) (T : Over S) (t' : SAB H T.left) (m : SABMap t' o.t T.hom)
    (hW : ∀ (T' : Over T.left) (k : ℤ) (x y : T' ⟶ t'.G) (x₀ y₀ : Over.mk (T'.hom ≫ T.hom) ⟶ o.t.G)
      (c : Γ(T'.left, ⊤)ˣ), x₀.left = x.left ≫ m.φ → y₀.left = y.left ≫ m.φ →
      (Out.WeilIs t'.G t'.PP.L k x y c ↔ Out.WeilIs o.t.G o.t.PP.L k x₀ y₀ c))
    (hLie : ∀ (k : Type) [Field k] (x : Sp k ⟶ T.left) (τ : 𝓞 E →+* k) (n : ℕ),
      LieMult t'.act x τ n ↔ LieMult o.t.act (x ≫ T.hom) τ n)
    (hamp : Out.RelAmple t'.G t'.PP.L) (hk : Out.KTriv t'.G t'.PP.L)
    {χ θ : D.La → (T ⟶ o.t.G)} (h : LevStr o b₂ T χ θ) :
    ∃ (o' : Obj D l₂ b₂ (T.hom ≫ s)) (m' : SABMap o'.t o.t T.hom),
      ((∀ a, (o'.eta a ^ (l₂.M / l.M)).left ≫ m'.φ = T.hom ≫ (o.eta a).left) ∧
        ∀ a, (o'.etaA a ^ (l₂.A / l.A)).left ≫ m'.φ = T.hom ≫ (o.etaA a).left) ∧
      (∀ a, (χ a).left = (o'.eta a).left ≫ m'.φ) ∧ ∀ a, (θ a).left = (o'.etaA a).left ≫ m'.φ := by sorry
