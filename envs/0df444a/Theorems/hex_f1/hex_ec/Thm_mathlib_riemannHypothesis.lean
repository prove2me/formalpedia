-- Prove2me | Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
-- name    : mathlib_riemannHypothesis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:56:39.417893+00:00
-- url     : https://prove2.me/theorems/f1eccbd4-3af0-46da-b120-55b13cc8d8db
-- title:
--   Riemann hypothesis (Mathlib's `RiemannHypothesis`)
-- statement:
--   **The Riemann hypothesis**, stated exactly as Mathlib's proposition `RiemannHypothesis`.
--
--   Let $\zeta$ denote the Riemann zeta function, extended to all of $\mathbb{C}$. Every zero $s$ of $\zeta$ that is not a trivial zero satisfies $\operatorname{Re}(s) = \tfrac12$. Precisely: for every $s \in \mathbb{C}$ with $\zeta(s) = 0$, if $s$ is not of the form $-2(n+1)$ for a natural number $n$ (the trivial zeros $-2, -4, -6, \dots$) and $s \neq 1$, then $\operatorname{Re}(s) = \tfrac12$.
--
--   The condition $s \neq 1$ appears because Mathlib's `riemannZeta` is a total function that assigns a conventional value at the pole $s = 1$. This is an open problem.
-- source:
--   Mathlib, Mathlib.NumberTheory.LSeries.RiemannZeta, definition RiemannHypothesis. B. Riemann, Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse (1859).

import Mathlib

theorem mathlib_riemannHypothesis : RiemannHypothesis := by sorry
