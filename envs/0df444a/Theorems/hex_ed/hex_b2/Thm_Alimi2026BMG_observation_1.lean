-- Prove2me | Theorems.hex_ed.hex_b2.Thm_Alimi2026BMG_observation_1
-- name    : Alimi2026BMG.observation_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:34.46515+00:00
-- url     : https://prove2.me/theorems/edb24e73-ba84-55df-8b5c-6838a28fecaa
-- title:
--   Observation 1: the all-home profile is a pure Nash equilibrium
-- statement:
--   In every game with valid costs, the profile where every agent stays home is a pure Nash equilibrium.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Observation 1

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem observation_1 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) :
    IsPNE G (fun _ => G.home) := by
  sorry

end Alimi2026BMG
