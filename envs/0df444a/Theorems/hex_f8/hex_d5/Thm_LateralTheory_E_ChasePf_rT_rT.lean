-- Prove2me | Theorems.hex_f8.hex_d5.Thm_LateralTheory_E_ChasePf_rT_rT
-- name    : LateralTheory.E.ChasePf.rT_rT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:22.280283+00:00
-- url     : https://prove2.me/theorems/f8d5e406-0624-584e-9092-646d670e0785
-- title:
--   Chase Pf: r T r T
-- statement:
--   The Chase Pf construction uses the r T r T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L68-L72

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf
variable {J : Type} [SmallCategory J] (D : J ⥤ Scheme.{0}) (c : Cone D) (j0 : J) (W : (D.obj j0).Opens)

theorem LateralTheory.E.ChasePf.rT_rT {l' l k : J} (g' : l' ⟶ l) (g : l ⟶ k) (f : k ⟶ j0) (f' : l ⟶ j0) (f'' : l' ⟶ j0)
    (h : g ≫ f = f') (h' : g' ≫ f' = f'') :
    rT D j0 W g' f' f'' h' ≫ rT D j0 W g f f' h = rT D j0 W (g' ≫ g) f f'' (by rw [Category.assoc, h, h']) := by sorry
