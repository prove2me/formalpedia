-- Prove2me | Theorems.hex_ec.hex_64.Thm_ElliottHalberstam_siegelWalfisz
-- name    : ElliottHalberstam.siegelWalfisz
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:38.430476+00:00
-- url     : https://prove2.me/theorems/ec649f04-7a1c-5e6d-b113-9b94fa73e238
-- title:
--   The Siegel–Walfisz theorem
-- statement:
--   For every $A > 0$ there is a constant $C > 0$ such that for all real $x > 2$ and all integers $q \ge 1$,
--   $$E_\psi(x; q) := \max_{(a,q)=1} \Big| \psi(x; q, a) - \frac{\psi(x)}{\varphi(q)} \Big| \le \frac{C x}{(\log x)^A},$$
--   where $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ and $\psi(x) = \sum_{n \le x} \Lambda(n)$. The usual statement restricts to $q \le (\log x)^A$; for larger $q$ the bound is trivial, so this uniform form is equivalent.
--
--   _Role:_ handles the small moduli in the proof of the Bombieri–Vinogradov theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L335-L336

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.siegelWalfisz : SiegelWalfiszStatement := by sorry
