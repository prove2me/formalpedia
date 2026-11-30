-- Prove2me | Theorems.hex_f4.hex_98.Thm_LateralTheory_E_trunc0Pf_cochainComplex_singleFunctor_zero_map_f_zero
-- name    : LateralTheory.E.trunc0Pf.cochainComplex_singleFunctor_zero_map_f_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:29.200141+00:00
-- url     : https://prove2.me/theorems/f4989225-dc97-5407-9b31-0ff749cd6f87
-- title:
--   trunc0 Pf: cochain Complex single Functor zero map f zero
-- statement:
--   The trunc0 Pf construction uses the cochain Complex single Functor zero map f zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CochainComplexSingleFunctorZeroMapFZero.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CochainComplexSingleFunctorZeroMapFZero.lean#L18-L22

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_ce.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_CochainComplexSingleFunctorZeroMapFZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits ZeroObject
open LateralTheory LateralTheory.E LateralTheory.E.trunc0Pf
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

theorem LateralTheory.E.trunc0Pf.cochainComplex_singleFunctor_zero_map_f_zero {A B : C} (f : A ⟶ B) :
    ((CochainComplex.singleFunctor C 0).map f).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ f ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv := by sorry
