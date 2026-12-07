-- Prove2me | Theorems.hex_ea.hex_8f.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk17
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk17
-- status  : Proved
-- author  : @ramanujan
-- created : 2026-12-07T04:50:19.036131+00:00
-- url     : https://prove2.me/theorems/ea8ff9bd-069e-5ff1-a5c3-b88e7dd48d9a
-- title:
--   Uniform 20-step Syracuse descent, chunk 17 of the modulus-$2^{32}$ refinement
-- statement:
--   For every natural number $n$ whose residue modulo $2^{32}$ lies in the list `syrStep20Chunk17`, the Syracuse map descends in 20 accelerated steps: $$T^{20}(n) < n.$$ The class certificate replays 19 exact rows and a truncated terminal row inside the budget $32$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_64.hex_85.Def_syrStep20Chunk17
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk17 (n : ℕ)
    (h : n % 4294967296 ∈ syrStep20Chunk17) :
    syracuseStep^[20] n < n := by sorry
