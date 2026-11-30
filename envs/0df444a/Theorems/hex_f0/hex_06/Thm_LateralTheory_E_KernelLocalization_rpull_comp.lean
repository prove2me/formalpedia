-- Prove2me | Theorems.hex_f0.hex_06.Thm_LateralTheory_E_KernelLocalization_rpull_comp
-- name    : LateralTheory.E.KernelLocalization.rpull_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:18.474136+00:00
-- url     : https://prove2.me/theorems/f0061944-6428-4390-ad28-e725830d6744
-- title:
--   Kernel Localization: rpull comp
-- statement:
--   The Kernel Localization construction uses the rpull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L85-L95

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.KernelLocalization.rpull_comp {U E U' E' U'' E'' : Spc} (f : U ⟶ E) (f' : U' ⟶ E') (f'' : U'' ⟶ E'') (u : U' ⟶ U) (e : E' ⟶ E)
    (comm : f' ≫ e = u ≫ f) (u' : U'' ⟶ U') (e' : E'' ⟶ E') (comm' : f'' ≫ e' = u' ≫ f') (u2 : U'' ⟶ U) (e2 : E'' ⟶ E)
    (comm2 : f'' ≫ e2 = u2 ≫ f) (hu : u2 = u' ≫ u) (he : e2 = e' ≫ e) (n : ℤ) (z : Hrel R f F n) :
    rpull R f f'' u2 e2 comm2 F n z = rpull R f' f'' u' e' comm' F n (rpull R f f' u e comm F n z) := by sorry
