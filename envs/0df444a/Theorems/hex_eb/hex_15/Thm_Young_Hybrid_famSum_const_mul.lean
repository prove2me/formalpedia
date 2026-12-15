-- Prove2me | Theorems.hex_eb.hex_15.Thm_Young_Hybrid_famSum_const_mul
-- name    : Young.Hybrid.famSum_const_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.681884+00:00
-- url     : https://prove2.me/theorems/eb15025a-8223-5331-8e65-5cb6030e68d3
-- title:
--   Homogeneity of the family sum
-- statement:
--   For a constant $c$, $\sum c f = c\sum f$ over the family.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L57-L67

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.famSum_const_mul (c : ℝ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    famSum Q k (fun q χ θ ↦ c * f q χ θ) = c * famSum Q k f := by sorry
