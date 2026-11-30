-- Prove2me | Theorems.hex_ef.hex_b5.Thm_Couret_fullSupport_mod30_iff_divisor
-- name    : Couret.fullSupport_mod30_iff_divisor
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:38:31.605858+00:00
-- url     : https://prove2.me/theorems/efb58a09-55db-4258-b10e-fa6038fceac5
-- title:
--   Residue subproducts exactly represent all divisor residues
-- statement:
--   Write $C=\mathbb Z/2\mathbb Z\times\mathbb Z/4\mathbb Z$, with residue map $\rho$ taking $(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)$ to $1,7,19,13,11,17,29,23$, respectively. Let $w$ be a word of natural primes, with total product $n$ coprime to 30. For every $u\in C$,
--
--   $$u\in U_{\rm all}(\operatorname{encode}_{30}(w))\iff\exists d\mid n,\ d\bmod30=\rho(u).$$
--
--   Selections may be empty or full; the empty factorization $n=1$ is allowed.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S4/ModularDivisorBridge.lean, lines 162–171; source file SHA-256 f72e04425efd9d90f42cc1765e52bcd661653cc739601fb88631de6f94f69c41; theorem Couret.fullSupport_mod30_iff_divisor

import Definitions.hex_13.hex_fc.Def_Couret_ModularDivisorBridge_2d9305253316
import Std
import Theorems.hex_d7.hex_41.Thm_Couret_coprime30_of_dvd
import Theorems.hex_1d.hex_2d.Thm_Couret_fullSupport_iff_divisor
import Theorems.hex_50.hex_af.Thm_Couret_fullSupport_map_iff
import Definitions.hex_31.hex_96.Def_Couret_DivisorCompleteness_e4011d047800

/-!
COU-87 S2M, 2026-10-30: the exact bridge from natural divisors to the
eight-letter modulo-30 automaton. Prime occurrences need not be distinct.
No finite 147-state / 101-class table is imported here.
-/

universe v
namespace Couret



namespace Choice











end Choice

theorem fullSupport_mod30_iff_divisor (w : Word Nat) (hp : w.primeFactors)
    (hc : Nat.gcd (total natProduct w) 30 = 1) (u : Code30) :
    fullSupport mod30Product (w.map encode30) u ↔
      ∃ d : Nat, d ∣ total natProduct w ∧ d % 30 = residue30 u := by sorry
















end Couret
