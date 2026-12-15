-- Prove2me | Theorems.hex_f1.hex_d9.Thm_Young_Hybrid_theorem11_of_props
-- name    : Young.Hybrid.theorem11_of_props
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:56.647903+00:00
-- url     : https://prove2.me/theorems/f1d9fd7b-b3e0-58b3-af53-bbf90299e6fb
-- title:
--   Bootstrap: Propositions 2.5 and 2.6 give Theorem 1.1
-- statement:
--   **The bootstrap**: Propositions 2.5 and 2.6, iterated from $H2(2)$, give Theorem 1.1.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Bootstrap`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Bootstrap.lean#L233-L270

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.theorem11_of_props
    (P25 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 allΘ e → H2 allΘ (2 - 1 / e))
    (P26 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 allΘ e → H1 allΘ (2 - 1 / e)) : Theorem11 := by sorry
