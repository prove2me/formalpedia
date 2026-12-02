-- Prove2me | Theorems.hex_e4.hex_d9.Thm_LateralTheory_E_TowerFinPf_relY_of_iso
-- name    : LateralTheory.E.TowerFinPf.relY_of_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:02.588786+00:00
-- url     : https://prove2.me/theorems/e4d93263-6803-5e11-8c43-d4fa4cbd507e
-- title:
--   Tower Fin Pf: rel Y of iso
-- statement:
--   The Tower Fin Pf construction uses the rel Y of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L13-L27

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)

theorem LateralTheory.E.TowerFinPf.relY_of_iso {A B A' B' : HomotopyCategory (Shv R) (ComplexShape.up ℤ)} (g : A ⟶ B) (g' : A' ⟶ B')
    (e₁ : A' ≅ A) (e₂ : B' ≅ B) (w : g' ≫ e₂.hom = e₁.hom ≫ g) (h : Tri.RelY (Yres R F) n g) :
    Tri.RelY (Yres R F) n g' := by sorry
