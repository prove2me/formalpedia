-- Prove2me | Theorems.hex_dd.hex_0d.Thm_IdentifyControl_corollary_3_3
-- name    : IdentifyControl.corollary_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:51.977517+00:00
-- url     : https://prove2.me/theorems/dd0deb67-06d9-528f-b508-e7dd0bbc2849
-- title:
--   Corollary 3.3 — a minimum-weight identifying set from an affine basis in time polynomial in $|E|$
-- statement:
--   There is an algorithm that, given a finite set $E$, weights $w:E\to\mathbb R$ and an affine basis $\{x_0,\dots,x_k\}\subseteq X$ of a convex set $X$, computes in time polynomial in $|E|$ a set $S\subseteq E$ that is identifying for $X$ and has minimum weight $\sum_{e\in S}w_e$ among all identifying sets for $X$.
--
--   Formally: one real-RAM program $P$ and one exponent $c$ such that on every input ($E=\{0,\dots,m-1\}$, $w$, an affine basis of some convex $X$) $P$ halts within $m^c+c$ steps and its output is an identifying set for $X$ of minimum weight.
--
--   Differences from the source:
--   - encoding: an algorithm running in (oracle-)polynomial time on real input → one program of the deterministic unit-cost real RAM (IdentifyControl.RealRAM; integer constants, exact field operations and comparisons on reals, index arithmetic without multiplication, unit-cost oracle calls) with input layout basisInput, halting within |E|^c + c steps on every input; reason: real data have no finite binary code; the real RAM is the standard model for strongly (oracle-)polynomial algorithms and allows no floor or packing tricks
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollary 3.3, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs

set_option autoImplicit false

namespace IdentifyControl

/-- **Corollary 3.3** (Klimm and Matuschke, arXiv:2602.16311v1, Corollary 3.3, p. 8 (PDF 9)). There
is an algorithm that, given a finite set `E`, a weight function `w : E → ℝ` and an affine basis
`{x₀, …, x_k} ⊆ X` of a convex set `X`, computes in polynomial time in `|E|` a subset `S ⊆ E` that
is an identifying set for `X` of minimum weight `∑_{e ∈ S} w_e`.

**Formalization Note** Algorithms with real inputs are programs of the deterministic unit-cost real
RAM (`Def_IdentifyControl_RealRAM`); the input layout is `basisInput` (`E = Fin m`). One program `P`
and one exponent `c` serve every input: on every `m`, `w`, basis and convex `X` having that affine
basis, `P` halts within `m^c + c` steps and its output is an identifying set for `X` whose weight
is at most that of every identifying set. Weights are arbitrary reals. -/
theorem corollary_3_3 :
    ∃ (P : Program) (c : ℕ), ∀ (m k : ℕ) (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)
      (X : Set (Fin m → ℝ)), Convex ℝ X → IsAffineBasisOf X xs →
        HaltsWithin P noOracle (basisInput w xs).1 (basisInput w xs).2 (m ^ c + c) ∧
        IsIdentifying X (outputSet P noOracle (basisInput w xs).1 (basisInput w xs).2
          (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying X S' →
          ∑ e ∈ outputSet P noOracle (basisInput w xs).1 (basisInput w xs).2 (m ^ c + c) m, w e ≤
            ∑ e ∈ S', w e := by sorry

end IdentifyControl
