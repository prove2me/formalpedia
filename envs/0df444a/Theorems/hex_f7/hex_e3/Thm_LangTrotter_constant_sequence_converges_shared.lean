-- Prove2me | Theorems.hex_f7.hex_e3.Thm_LangTrotter_constant_sequence_converges_shared
-- name    : LangTrotter.constant_sequence_converges_shared
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-01T21:17:42.216207+00:00
-- url     : https://prove2.me/theorems/f7e3bbdc-a171-5122-a589-0fd883b9470c
-- title:
--   Serre infrastructure: convergence of the constant formula (shared-definition version)
-- statement:
--   For a nonsingular non-CM integral short Weierstrass model $E:y^2=x^3+Ax+B$ and a fixed integer $a$, the sequence $n!\,D_{E,a}(n!)$ converges, where $D_{E,a}(m)$ is the density of good-reduction primes whose trace is congruent to $a$ modulo $m$. The limit defines the Lang–Trotter constant $C_{E,a}=\frac2\pi\lim_n n!\,D_{E,a}(n!)$. This is the convergence of the constant's defining sequence, an input separate from the fixed-trace asymptotic.
-- source:
--   S. Lang and H. Trotter, Frobenius distributions in GL2-extensions, LNM 504 (1976); S. Baier and M. Jones, IMRN 2009, 433–461, Conjecture 1 and equation (17).

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter
open LangTrotter

namespace LangTrotter
theorem constant_sequence_converges_shared (A B a : ℤ)
    (hΔ : discriminant A B ≠ 0) (hNC : NonCM A B) :
    Filter.Tendsto (densitySequence A B a) Filter.atTop
      (nhds (realLimit (densitySequence A B a))) := by sorry
end LangTrotter
