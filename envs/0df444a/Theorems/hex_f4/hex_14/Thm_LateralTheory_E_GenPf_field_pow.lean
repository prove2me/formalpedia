-- Prove2me | Theorems.hex_f4.hex_14.Thm_LateralTheory_E_GenPf_field_pow
-- name    : LateralTheory.E.GenPf.field_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:25.393244+00:00
-- url     : https://prove2.me/theorems/f414c509-3419-558c-9fc6-35556281dea6
-- title:
--   Gen Pf: field pow
-- statement:
--   The Gen Pf construction uses the field pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L23-L31

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf

theorem LateralTheory.E.GenPf.field_pow {q : ℕ} {K : Type} [Field K] (ζ : Prim q K) (a b : ZMod q) :
    ζ.1 ^ (a * b).val = (ζ.1 ^ a.val) ^ b.val := by sorry
