-- Prove2me | Theorems.hex_ec.hex_23.Thm_P2M_LateralTheory_E_BaseLocLocPf_loc_equiv__5ce41718929b
-- name    : P2M_LateralTheory_E_BaseLocLocPf_loc_equiv__5ce41718929b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:53.714208+00:00
-- url     : https://prove2.me/theorems/ec234d38-db79-4e92-b543-a044e21a0030
-- title:
--   P2 M Lateral Theory E Base Loc Loc Pf loc equiv  5ce41718929b: P2 M Lateral Theory E Base Loc Loc Pf loc equiv  5ce41718929b
-- statement:
--   The P2 M Lateral Theory E Base Loc Loc Pf loc equiv  5ce41718929b construction uses the P2 M Lateral Theory E Base Loc Loc Pf loc equiv  5ce41718929b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseLocLocPf.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseLocLocPf.lean#L25-L29

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_4b.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_BaseLocLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.BaseLocLocPf

theorem P2M_LateralTheory_E_BaseLocLocPf_loc_equiv__5ce41718929b {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (e : B ≃+* C) :
    @IsLocalization _ _ M _ _ ((e : B →+* C).comp (algebraMap A B)).toAlgebra := by sorry

alias «LateralTheory».«E».«BaseLocLocPf».«loc_equiv'» := P2M_LateralTheory_E_BaseLocLocPf_loc_equiv__5ce41718929b
