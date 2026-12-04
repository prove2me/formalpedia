-- Prove2me | Theorems.hex_e7.hex_9d.Thm_StrictBoundedRuns_Christoffel_phaseClock_power_eq
-- name    : StrictBoundedRuns.Christoffel.phaseClock_power_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T16:08:30.782491+00:00
-- url     : https://prove2.me/theorems/e79da6ee-6abf-5e8d-8394-8684cea88ae7
-- title:
--   The phase unit is an n-th root of 32/27 modulo 2^K - 3^P
-- statement:
--   Use the guarded maps $A,B$ of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$ and $B(x)=(3^{10}x+5103)/2^{16}$. A word $w$ over $\{A,B\}$ has binary clock $K(w)=\sum b_a$ (`wordClock`, $b_A=11$, $b_B=16$), ternary clock $P(w)=\sum t_a$ (`wordTernary`, $t_A=7$, $t_B=10$) and integer numerator $N(w)$ (`wordNumerator`) with $2^{K(w)}\,w(x)=3^{P(w)}x+N(w)$; `cycleDenominator w` $=2^{K(w)}-3^{P(w)}$. A strict cycle with word $w$ is a positive integer $x$ with $(2^{K}-3^{P})x=N(w)$. For coprime $u,v$, `mechanicalWord u v` is the lower Christoffel word with $u$ letters $A$ and $v$ letters $B$.
--
--   **Theorem.** Let $u,v$ be coprime naturals, $K=11u+16v$, $P=7u+10v$, $D=2^K-3^P$, and suppose $3^P<2^K$. With $a,b,T$ as above ($ub=va+1$),
--
--   $$T^{\,u+v}=32\cdot 27^{-1}\quad\text{in } \mathbb Z/D\mathbb Z .$$
--
--   The ratio $32/27$ of the two inverse slopes is thus an $n$-th power modulo $D$, where $n=u+v$ is the cycle length.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR14.lean, sha256 edb2bcb3ea8b04ca91d3e0ee26e83e676a8ee601fbed49353b1a4b7a2e3aada3. Original formalization of this contribution; no external source. Theorem phaseClock_power_eq.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns.Christoffel

theorem phaseClock_power_eq (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    phaseClockT (phaseClockD u v) a b ^ (u + v) =
      (32 : ZMod (phaseClockD u v)) * (27 : ZMod (phaseClockD u v))⁻¹ := by sorry

end StrictBoundedRuns.Christoffel
