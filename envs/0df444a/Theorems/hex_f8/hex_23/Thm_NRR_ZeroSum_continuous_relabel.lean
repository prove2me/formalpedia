-- Prove2me | Theorems.hex_f8.hex_23.Thm_NRR_ZeroSum_continuous_relabel
-- name    : NRR.ZeroSum.continuous_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:26.230545+00:00
-- url     : https://prove2.me/theorems/f823ece0-5c11-468c-a22f-cc3e92739676
-- title:
--   Zero Sum: continuous relabel
-- statement:
--   Relabelling is continuous for the subtype topology on `ZeroSum n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Representation/ZeroSum.lean#L94-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Representation/ZeroSum.lean#L94-L98

import Mathlib
import Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum
set_option autoImplicit true
open NRR
variable {n : ℕ}

theorem NRR.ZeroSum.continuous_relabel (σ : Equiv.Perm (Fin n)) :
    Continuous fun v : ZeroSum n => ZeroSum.relabel σ v := by sorry
