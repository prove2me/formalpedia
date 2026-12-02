-- Prove2me | Theorems.hex_f5.hex_7b.Thm_LateralTheory_E_ChainsDiscCoprodPf_cofan_of_isos
-- name    : LateralTheory.E.ChainsDiscCoprodPf.cofan_of_isos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:10.734168+00:00
-- url     : https://prove2.me/theorems/f57b635c-2259-5a82-9259-c0e94ac4defa
-- title:
--   Chains Disc Coprod Pf: cofan of isos
-- statement:
--   The Chains Disc Coprod Pf construction uses the cofan of isos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainsDiscCoprodPf.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainsDiscCoprodPf.lean#L21-L38

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_e8.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_ChainsDiscCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChainsDiscCoprodPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.ChainsDiscCoprodPf.cofan_of_isos {C : Type*} [Category C] {ι : Type} {A A' : ι → C} {B B' : C}
    (a : ∀ j, A' j ≅ A j) (b : B' ≅ B) (f : ∀ j, A j ⟶ B) (f' : ∀ j, A' j ⟶ B')
    (hf : ∀ j, f' j = (a j).hom ≫ f j ≫ b.inv) (hc : IsColimit (Cofan.mk B f)) :
    Nonempty (IsColimit (Cofan.mk B' f')) := by sorry
