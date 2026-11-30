-- Prove2me | Theorems.hex_fd.hex_01.Thm_LateralTheory_E_SecondDegreeKilling_Comp_rpull_comp
-- name    : LateralTheory.E.SecondDegreeKilling.Comp.rpull_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:14:05.44574+00:00
-- url     : https://prove2.me/theorems/fd017a97-d76a-5e2c-bb09-8452b8187cb3
-- title:
--   Comp: rpull comp
-- statement:
--   The Comp construction uses the rpull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/HkpullComp.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/HkpullComp.lean#L25-L30

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Comp
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut CochainComplex.HomComplex

theorem LateralTheory.E.SecondDegreeKilling.Comp.rpull_comp (R : Type) [CommRing R] {U E U' E' U'' E'' : Spc} (f : U ⟶ E) (f' : U' ⟶ E') (f'' : U'' ⟶ E'')
    (u : U' ⟶ U) (e : E' ⟶ E) (comm : f' ≫ e = u ≫ f) (u' : U'' ⟶ U') (e' : E'' ⟶ E') (comm' : f'' ≫ e' = u' ≫ f')
    (comm'' : f'' ≫ (e' ≫ e) = (u' ≫ u) ≫ f) (F : Shv R) (n : ℤ) (y : Hrel R f F n) :
    rpull R f' f'' u' e' comm' F n (rpull R f f' u e comm F n y) = rpull R f f'' (u' ≫ u) (e' ≫ e) comm'' F n y := by sorry
