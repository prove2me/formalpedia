-- Prove2me | Theorems.hex_e5.hex_1b.Thm_Alimi2026BMG_observation_5
-- name    : Alimi2026BMG.observation_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:37.887164+00:00
-- url     : https://prove2.me/theorems/e51b05a5-472b-52be-869c-14ddae34ae5e
-- title:
--   Observation 5: if all regular costs are at least 1, the optimum welfare is 0
-- statement:
--   If every agent pays at least 1 at every regular location, then every profile has welfare at most 0, and the all-home profile has welfare 0.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Observation 5

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem observation_5 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (h1 : ∀ a l, l ≠ G.home → 1 ≤ G.p a l) :
    (∀ s : A → L, welfare G s ≤ 0) ∧ welfare G (fun _ => G.home) = 0 := by
  sorry

end Alimi2026BMG
