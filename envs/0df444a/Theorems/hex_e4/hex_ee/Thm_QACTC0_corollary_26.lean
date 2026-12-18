-- Prove2me | Theorems.hex_e4.hex_ee.Thm_QACTC0_corollary_26
-- name    : QACTC0.corollary_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:30.346654+00:00
-- url     : https://prove2.me/theorems/e4eefff8-576a-5cfb-ae69-6f0b82583139
-- title:
--   Corollary 26 — indexing needs fanout $n^{\Omega(1)}$ in constant-depth threshold circuits
-- statement:
--   **Corollary 26.** For every depth $d$ there are $\varepsilon>0$ and $N$ such that for every $n=2^\ell\ge N$, every circuit over $\{\neg,(\mathrm{Th}_{\ge k})_{k\ge0}\}$ of depth at most $d$ computing $\mathrm{Ind}:\{0,1\}^n\times\{0,1\}^{\log n}\to\{0,1\}$, $\mathrm{Ind}(x,i)=x_{i_1\cdots i_{\log n}}$, has fanout at least $n^{\varepsilon}$.
--
--   Differences from the source:
--   - encoding: $n$ arbitrary with $\log n$ address bits → $n=2^\ell$; reason: the domain $\{0,1\}^n\times\{0,1\}^{\log n}$ presupposes that $\log n$ is an integer
--   - reading: constant-depth circuit, fanout $n^{\Omega(1)}$ → for every fixed depth $d$ some $\varepsilon_d>0$ and $N_d$; reason: as in Theorem 25
--   - encoding: fanout of each gate → maximum over gates and input variables, with multiplicity; reason: as in Theorem 25
--   - encoding: a constant-depth circuit of gate set $\{\neg,(\mathrm{Th}_{\ge k})_{k\ge0}\}$ (no size bound) → `BoolCircuit` with `tcGates` of any size, depth at most $d$, threshold gates of every arity including $0$ (constants); reason: as printed: the statement bounds no size; $\mathrm{Th}_{\ge0}$ and $\mathrm{Th}_{\ge1}$ of zero inputs are the constants
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 26, p. 23

import Mathlib
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix

namespace QACTC0

/-- **Corollary 26** (arXiv:2601.03243v1, p. 23). Every constant-depth circuit over
`{¬, (Th_{≥k})_{k≥0}}` computing `Ind : {0,1}^n × {0,1}^{log n} → {0,1}` has fanout `n^{Ω(1)}`; stated
for `n = 2^ℓ`. -/
theorem corollary_26 :
    ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ ℓ : ℕ, N ≤ 2 ^ ℓ →
      ∀ Γ : BoolCircuit (2 ^ ℓ + ℓ), Γ.UsesGates tcGates → Γ.DepthLE d →
        Γ.Computes (indFn ℓ) → ((2 ^ ℓ : ℕ) : ℝ) ^ ε ≤ Γ.fanout := by sorry

end QACTC0
