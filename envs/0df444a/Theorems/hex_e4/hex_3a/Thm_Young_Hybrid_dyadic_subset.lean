-- Prove2me | Theorems.hex_e4.hex_3a.Thm_Young_Hybrid_dyadic_subset
-- name    : Young.Hybrid.dyadic_subset
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:03.369107+00:00
-- url     : https://prove2.me/theorems/e43afa7a-00a0-5b70-bfd5-af2b9230a98d
-- title:
--   The dyadic range lies in [-|T|,|T|]
-- statement:
--   The dyadic range $\{t: T/2\le|t|\le T\}$ is contained in $[-|T|,|T|]$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L168-L172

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

theorem Young.Hybrid.dyadic_subset (T : ℝ) : dyadic T ⊆ Set.Icc (-|T|) |T| := by sorry
