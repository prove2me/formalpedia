-- Prove2me | Theorems.hex_fc.hex_9a.Thm_NoisyStorageOT_claim_3
-- name    : NoisyStorageOT.claim_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:17.518629+00:00
-- url     : https://prove2.me/theorems/fc9a9b39-cbfb-5311-8471-b75ed11eb040
-- title:
--   Claim 3 (corrected: Helstrom $\tfrac12$ in (B1)): $\max_MB(M)$ is attained by a measurement proportional to $\{gFg^\dagger:g\in G\}$
-- statement:
--   Let $r\in[0,1]$. There is a qubit operator $F\ne0$ such that $M_F=\{gFg^\dagger/\sqrt{2\mathrm{Tr}(F^\dagger F)}\}_{g\in G}$, $G=\{I,X,Z,XZ\}$, is a measurement and
--   $$B(M)\le B(M_F)$$
--   for every qubit measurement $M$ with finitely many outcomes. In particular the maximum of $B$ is attained by $M_F$.
--
--   Differences from the source:
--   - correction: Eq. (B1): $p_b=\sum_kp_{k|b}(\tfrac12+\tfrac14\|p_{0|kb}\mathcal N(\tilde\sigma^k_{0,b})-p_{1|kb}\mathcal N(\tilde\sigma^k_{1,b})\|_{tr})$ → $p^M_b$ = Bob's optimal success probability $=\sum_kp_{k|b}(\tfrac12+\tfrac12\|\cdots\|_{tr})$ (definition `succProb`); reason: Helstrom's formula has $\tfrac12$; with the printed $\tfrac14$ storing the qubit gives $(2+r)/4\neq(1+r)/2$, contradicting Theorem 2 (counterexample: $r=1$, $M=\{I\}$, printed value $3/4$, true value $1$)
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - reading: "a measurement proportional to $\{gFg^\dagger|g\in G\}$" → $\{gFg^\dagger/\sqrt{2\mathrm{Tr}(F^\dagger F)}\}_{g\in G}$ with $F\ne0$; reason: the only positive multiple of $\{gFg^\dagger\}$ that is a measurement, since $\sum_{g}gF^\dagger Fg^\dagger=2\mathrm{Tr}(F^\dagger F)I$; the maximum is over all finite-outcome measurements
--   - encoding: "a measurement operator $F$" → any qubit operator $F\ne0$; reason: $M_F$ is unchanged under $F\mapsto cF$, $c>0$, and every $F\ne0$ is a positive multiple of a measurement operator, so the existential is the same
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Claim 3 (proof of Theorem 2)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.claim_3

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Claim 3 (Appendix B, p. 11).

"Claim 3 Let `G = {I, X, Z, XZ}`. There exists a measurement operator `F` such that the maximum of
`B(M)` over all measurements `M` is achieved by a measurement proportional to `{gFg† | g ∈ G}`."

The measurement proportional to `{gFg†}` is `pauliMeas F = {gFg†/√(2 Tr(F†F))}`; the maximum is over
all measurements with finitely many outcomes.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem claim_3 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ, F ≠ 0 ∧ IsMeas (pauliMeas F) ∧
      ∀ (K : Type) [Fintype K] [DecidableEq K] (M : K → Matrix (Fin 2) (Fin 2) ℂ),
        IsMeas M → Bval r M ≤ Bval r (pauliMeas F) := by sorry

end NoisyStorageOT
