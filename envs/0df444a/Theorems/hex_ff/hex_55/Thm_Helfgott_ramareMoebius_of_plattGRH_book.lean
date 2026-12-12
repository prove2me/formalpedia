-- Prove2me | Theorems.hex_ff.hex_55.Thm_Helfgott_ramareMoebius_of_plattGRH_book
-- name    : Helfgott.ramareMoebius_of_plattGRH_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T06:20:31.83233+00:00
-- url     : https://prove2.me/theorems/ff5579ae-4c6f-5eca-b61f-6e18b1740e24
-- title:
--   Helfgott.ramareMoebius_of_plattGRH_book
-- statement:
--   Helfgott's formalization of his note `mobius003.tex` (Lean development `Garald1/RSBounds`, module `RSBounds.Moebius003`): the Riemann hypothesis below height $1894438.5122$ implies, via Schoenfeld's bound and Ramare's recursion, that $\bigl|\sum_{n\le x}\mu(n)/n\bigr|\le 0.03/\log x$ for all $x\ge 11815$. Its own ingredients are all computational: Schoenfeld (5.6b*) at that height (from Rosser--Schoenfeld), a kernel-checked $|\psi(x)-x|\le 0.8\sqrt x$ on $[1500,10^{10}]$, and kernel-checked bounds for $M(x)=\sum_{n\le x}\mu(n)$ and $\sum_{n\le x}\mu(n)/n$. Stated here as the single input needed by the ternary Goldbach development.

import Mathlib
import Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
import Definitions.hex_1a.hex_73.Def_V2T44_RamareMoebiusDef

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace Helfgott

/-- Helfgott's `mobius003` (Garald1/RSBounds): `PlattGRH` implies `RamareMoebius`. -/
theorem ramareMoebius_of_plattGRH_book (h : TernaryGoldbach.PlattGRH) :
    TernaryGoldbach.RamareMoebius := by sorry

end Helfgott
