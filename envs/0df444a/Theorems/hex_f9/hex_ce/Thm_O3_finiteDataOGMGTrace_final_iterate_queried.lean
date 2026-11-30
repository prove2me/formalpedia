-- Prove2me | Theorems.hex_f9.hex_ce.Thm_O3_finiteDataOGMGTrace_final_iterate_queried
-- name    : O3.finiteDataOGMGTrace_final_iterate_queried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:38:55.864601+00:00
-- url     : https://prove2.me/theorems/f9ce96bf-791e-539c-9b9a-29008cf9e57e
-- title:
--   O3: finite Data OGMGTrace final iterate queried
-- statement:
--   The O3 construction uses the finite Data OGMGTrace final iterate queried property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L228-L238
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L228-L238

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.finiteDataOGMGTrace_final_iterate_queried {d n : ℕ}
    (hn : 1 ≤ n) (oracle : PairOracle d) (newIterates : Fin n → Vec d)
    (terminalDescent : Vec d) :
    WasQueried (finiteDataOGMGTrace oracle newIterates terminalDescent)
      (newIterates ⟨n - 1, Nat.sub_lt (by omega) (by omega)⟩) := by sorry
