-- Prove2me | Theorems.hex_fe.hex_03.Thm_LateralTheory_DivDb_ExpVanPf_coeff_F
-- name    : LateralTheory.DivDb.ExpVanPf.coeff_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:36.23338+00:00
-- url     : https://prove2.me/theorems/fe0356e5-db15-5dbc-a612-6d02eaf7cc95
-- title:
--   Exp Van Pf: coeff F
-- statement:
--   The Exp Van Pf construction uses the coeff F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L47-L60

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ExpVanPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C] {N : ℕ}

theorem LateralTheory.DivDb.ExpVanPf.coeff_F (hT : TanField) (S : Submonoid (Mat C N)) (Y : Mat C N) (hY : Y ∈ Tan (S : Set (Mat C N))) :
    ∀ k, ∀ f ∈ Van (S : Set (Mat C N)), PowerSeries.coeff k (F Y f) = 0 := by sorry
