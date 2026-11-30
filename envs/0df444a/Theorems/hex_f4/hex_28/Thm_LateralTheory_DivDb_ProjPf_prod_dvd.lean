-- Prove2me | Theorems.hex_f4.hex_28.Thm_LateralTheory_DivDb_ProjPf_prod_dvd
-- name    : LateralTheory.DivDb.ProjPf.prod_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:54.283161+00:00
-- url     : https://prove2.me/theorems/f428be09-ed5a-49ed-9364-5cab963c11cc
-- title:
--   Proj Pf: prod dvd
-- statement:
--   The Proj Pf construction uses the prod dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L15-L19

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_53.hex_51.Def_Development_EtaleCohomology_DivisorCycles_ProjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ProjPf
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.ProjPf.prod_dvd (e : Fin n → C) (he : Function.Injective e) (f : C[X]) (hf : ∀ k, f.eval (e k) = 0) :
    (∏ k, (X - Polynomial.C (e k))) ∣ f := by sorry
