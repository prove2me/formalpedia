-- Prove2me | Theorems.hex_f9.hex_bd.Thm_AmortizedEnt_eqs_7_2_7_7
-- name    : AmortizedEnt.eqs_7_2_7_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:36.374677+00:00
-- url     : https://prove2.me/theorems/f9bd1e32-4e53-51ef-a34c-c9030cf11273
-- title:
--   Eqs. (7.2)–(7.7) — $V(\omega)\le nV_A(\mathcal N)$ for protocols with free channels between channel uses (corrected: the initial state is free)
-- statement:
--   In a resource theory with a resourcefulness measure $V$ (monotone non-increasing under free channels, zero on free states) every protocol that accesses a channel $\mathcal N$ a total of $n\ge1$ times, with free channels before the first use, between uses and after the last use, and whose state $\rho_{R_1A_1}$ before the first channel use is free, produces a final state $\omega$ with
--   $$V(\omega)\le n\,V_A(\mathcal N).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - correction: no assumption on the first state ρ_{R_1A_1} (the chain uses V(ρ_{R_1A_1}) = 0 at (7.3)) → the state ρ_{R_1A_1} = F_1(1) before the first channel use is free (premise hfirst); reason: (7.3) needs V(ρ_{R_1A_1}) = 0; without the premise the bound fails: free channels from the trivial system may prepare a resourceful state (counterexample in DISPROOF.md: V = min(D(·‖π), c), N = id, n = 1 gives V(ω) = min(1, c) > 0 = V_A(N)); excluded: protocols whose first state is not free (the counterexample case; theories whose trivial state is free satisfy the premise automatically)
--   - encoding: V real-valued or +∞; differences V(σ) − V(ρ) → EReal values with Lean's ⊤ − ⊤ = ⊥ in V_A; reason: a ⊥ term can only lower V_A, so the stated bound is at least as strong as any reading of the supremum
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Eqs. (7.2)-(7.7) (Section 7), amortized resourcefulness bound, p. 24 (PDF p. 24)

import Mathlib
import Definitions.hex_b6.hex_57.Def_AmortizedEnt_ResourceTheory

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Eqs. (7.2)–(7.7)** (arXiv:1707.07721v3, Section 7, pp. 24–25). In a resource theory with a
resourcefulness measure `V` (monotone under free channels, zero on free states), every protocol
that accesses `N` a total of `n ≥ 1` times with free channels in between has final state `ω` with
`V(ω) ≤ n V_A(N)`. Disclosed premise (the paper's step (7.3), `V(ρ_{R₁A₁}) = 0`): the state
`ρ_{R₁A₁} = F₁(1)` before the first channel use is free. -/
theorem eqs_7_2_7_7 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (T : ResourceTheory) (V : StateFun) (hV : IsResourceMeasure T V)
    (N : WildeQIT.QChannel A B) (n : ℕ) (hn : 1 ≤ n) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : ResourceProtocol T N n Ω) (hfirst : T.IsFree (P.before 0)) :
    V.val P.finalState ≤ (n : EReal) * amortizedResource V N := by sorry

end AmortizedEnt
