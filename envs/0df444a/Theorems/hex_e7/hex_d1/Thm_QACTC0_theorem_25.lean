-- Prove2me | Theorems.hex_e7.hex_d1.Thm_QACTC0_theorem_25
-- name    : QACTC0.theorem_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:25.397439+00:00
-- url     : https://prove2.me/theorems/e7d1c61a-fcc9-5e90-a683-eb28c73287cd
-- title:
--   Theorem 25 — a function on $\log n$ bits needing fanout $n^{\Omega(1)}$ in constant-depth threshold circuits
-- statement:
--   **Theorem 25.** There is a family $f=(f_n)$, $f_n:\{0,1\}^{\lfloor\log_2 n\rfloor}\to\{0,1\}$, such that for every depth $d$ there are $\varepsilon>0$ and $N$ with the following property: for $n\ge N$, every circuit over the gate set $\{\neg,(\mathrm{Th}_{\ge k})_{k\ge0}\}$ (unbounded fanin, any size) of depth at most $d$ computing $f_n$ has fanout at least $n^{\varepsilon}$.
--
--   Differences from the source:
--   - reading: $\log(n)$ bits → $\lfloor\log_2 n\rfloor$ bits; reason: the paper does not fix the base or rounding; the counting argument is unchanged
--   - reading: constant-depth circuit, fanout $n^{\Omega(1)}$ → for every fixed depth $d$ some $\varepsilon_d>0$ and $N_d$ with fanout $\ge n^{\varepsilon_d}$ for $n\ge N_d$; $f$ is chosen before $d$; reason: the printed quantifier order ('there exists $f$ such that, if $f$ can be computed by a constant-depth circuit …')
--   - encoding: fanout = maximal number of output wires of each gate (p. 8) → maximum over gates and input variables, wires counted with multiplicity; reason: input variables are the circuit's sources; without them a variable could be copied by $\neg\neg$ gates and the statement would be false
--   - encoding: a constant-depth circuit of gate set $\{\neg,(\mathrm{Th}_{\ge k})_{k\ge0}\}$ (no size bound) → `BoolCircuit` with `tcGates` of any size, depth at most $d$, threshold gates of every arity including $0$ (constants); reason: as printed: the statement bounds no size; $\mathrm{Th}_{\ge0}$ and $\mathrm{Th}_{\ge1}$ of zero inputs are the constants
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 25, p. 23

import Mathlib
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix

namespace QACTC0

/-- **Theorem 25** (arXiv:2601.03243v1, p. 23). There is a function `f : {0,1}^{log n} → {0,1}` such
that every constant-depth circuit over `{¬, (Th_{≥k})_{k≥0}}` computing `f` has fanout `n^{Ω(1)}`:
one family `f` (chosen first) such that for every depth `d` there are `ε > 0` and `N` with fanout
`≥ n^ε` for every depth-`d` threshold circuit computing `f n`, `n ≥ N`. `log n = ⌊log₂ n⌋`. -/
theorem theorem_25 :
    ∃ f : (n : ℕ) → (Fin (Nat.log 2 n) → Bool) → Bool, ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ Γ : BoolCircuit (Nat.log 2 n),
        Γ.UsesGates tcGates → Γ.DepthLE d → Γ.Computes (f n) → (n : ℝ) ^ ε ≤ Γ.fanout := by sorry

end QACTC0
