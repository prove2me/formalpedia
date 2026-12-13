-- Prove2me | Theorems.hex_ff.hex_e7.Thm_Dewan2026Eventown_exists_minDistinguishing
-- name    : Dewan2026Eventown.exists_minDistinguishing
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:52.278997+00:00
-- url     : https://prove2.me/theorems/ffe7e078-6fca-5064-9fa9-299abf634fa4
-- title:
--   An inclusion-minimal distinguishing set exists
-- statement:
--   Every family F has an inclusion-minimal distinguishing set S.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem, first line

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem exists_minDistinguishing {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∃ S, IsMinDistinguishing F S := by
  sorry

end Dewan2026Eventown
