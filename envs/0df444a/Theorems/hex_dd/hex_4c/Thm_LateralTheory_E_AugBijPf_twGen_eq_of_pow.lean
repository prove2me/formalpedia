-- Prove2me | Theorems.hex_dd.hex_4c.Thm_LateralTheory_E_AugBijPf_twGen_eq_of_pow
-- name    : LateralTheory.E.AugBijPf.twGen_eq_of_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:33.33332+00:00
-- url     : https://prove2.me/theorems/dd4cd1d1-35a1-5fa0-91fb-17fb22a28dd1
-- title:
--   Aug Bij Pf: tw Gen eq of pow
-- statement:
--   The Aug Bij Pf construction uses the tw Gen eq of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L190-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L190-L198

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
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
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf

theorem LateralTheory.E.AugBijPf.twGen_eq_of_pow {q : ℕ} {U : Scheme.{0}} (ξ ζ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    twGen 0 ξ = twGen 0 ζ := by sorry
