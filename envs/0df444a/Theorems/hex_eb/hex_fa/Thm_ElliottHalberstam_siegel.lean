-- Prove2me | Theorems.hex_eb.hex_fa.Thm_ElliottHalberstam_siegel
-- name    : ElliottHalberstam.siegel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:43.698268+00:00
-- url     : https://prove2.me/theorems/ebfa7765-eedd-5b43-94b8-da3d907a91c9
-- title:
--   Siegel's theorem
-- statement:
--   For every $\varepsilon > 0$ there is a constant $c = c(\varepsilon) > 0$ such that for every modulus $q \ge 1$ and every real non-principal Dirichlet character $\chi$ modulo $q$ (that is, $\chi \ne \chi_0$ and $\chi^2 = \chi_0$),
--   $$|L(1, \chi)| \ge c\, q^{-\varepsilon}.$$
--   Here $L(s,\chi)$ is Mathlib's Dirichlet $L$-function `DirichletCharacter.LFunction`. The constant is ineffective.
--
--   _Role:_ the key input for the Siegel–Walfisz theorem, which bounds the error term for primes in progressions with small moduli.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L233-L331

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.siegel : SiegelStatement := by sorry
