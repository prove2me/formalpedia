-- Prove2me | Theorems.hex_fc.hex_b4.Thm_LateralTheory_E_MulPf_twGen_pow
-- name    : LateralTheory.E.MulPf.twGen_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:38.417299+00:00
-- url     : https://prove2.me/theorems/fcb48ca7-0e0c-55b6-bdcb-66ccf7d46e94
-- title:
--   Mul Pf: tw Gen pow
-- statement:
--   The Mul Pf construction uses the tw Gen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L21-L30

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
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
open LateralTheory LateralTheory.E LateralTheory.E.MulPf

theorem LateralTheory.E.MulPf.twGen_pow {q : ℕ} (m : ℤ) {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    twGen m ξ = (ULift.up.{1} ((a ^ m : (ZMod q)ˣ) : ZMod q)) • twGen m ζ := by sorry
