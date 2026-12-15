-- Prove2me | Theorems.hex_e5.hex_d8.Thm_Young_Hybrid_mem_moduli
-- name    : Young.Hybrid.mem_moduli
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:03.899469+00:00
-- url     : https://prove2.me/theorems/e5d821e5-7118-5699-9223-613513fda858
-- title:
--   Description of the moduli set
-- statement:
--   If $q$ is in the moduli set for $(Q,k)$ then $1\le q$, $Q/2<q\le Q$ and $\gcd(q,k)=1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L183-L194

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.mem_moduli {Q : ℝ} {k q : ℕ} (hq : q ∈ moduli Q k) :
    1 ≤ q ∧ (q : ℝ) ≤ Q ∧ Q / 2 < q ∧ Nat.Coprime q k := by sorry
