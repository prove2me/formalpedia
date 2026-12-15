-- Prove2me | Theorems.hex_de.hex_6d.Thm_Young_Hybrid_famSum_add
-- name    : Young.Hybrid.famSum_add
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.385468+00:00
-- url     : https://prove2.me/theorems/de6d4637-97e0-5c2d-8818-fd47a874610b
-- title:
--   Additivity of the family sum
-- statement:
--   The family sum is additive: $\sum (f+g)=\sum f+\sum g$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L47-L55

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.famSum_add (f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    famSum Q k (fun q χ θ ↦ f q χ θ + g q χ θ) = famSum Q k f + famSum Q k g := by sorry
