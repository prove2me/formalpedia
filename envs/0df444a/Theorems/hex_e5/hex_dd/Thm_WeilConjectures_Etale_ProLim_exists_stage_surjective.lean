-- Prove2me | Theorems.hex_e5.hex_dd.Thm_WeilConjectures_Etale_ProLim_exists_stage_surjective
-- name    : WeilConjectures.Etale.ProLim.exists_stage_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:05:01.268682+00:00
-- url     : https://prove2.me/theorems/e5ddb355-5d48-55e6-a5ce-3005c93c0a14
-- title:
--   Joint surjectivity of descended covers holds at a finite stage
-- statement:
--   In a cofiltered system of schemes, a finite family of morphisms descended from a stage that is jointly surjective on the limit is already jointly surjective at some later finite stage.
-- source:
--   EGA IV₃, §8; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c)
variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  {ι : Type*} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} (d : ∀ α, DescHom (a α) (V' α) V)
include hc

theorem WeilConjectures.Etale.ProLim.exists_stage_surjective {l₀ : Over i} (b'₀ : ∀ α, l₀.left ⟶ k α)
    (h₀ : ∀ α, b'₀ α ≫ a α = l₀.hom)
    (hsurj : ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left) :
    ∃ (l : Over i) (g : l ⟶ l₀), ∀ x, ∃ α, x ∈ Set.range
      (descStageAt (d α) l (g.left ≫ b'₀ α) (at_cond_trans g (b'₀ α) (h₀ α))).left := by sorry
