-- Prove2me | Theorems.hex_f1.hex_cb.Thm_AgnosticTNS_Aux_S4_claim_4_1
-- name    : AgnosticTNS.Aux.S4.claim_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:50.097312+00:00
-- url     : https://prove2.me/theorems/f1cb0ab5-475d-5e3b-aabe-8b34633ecde6
-- title:
--   Claim 4.1: exact disentangling of $|S|-\lceil\log_d R\rceil$ qudits from a rank bound
-- statement:
--   This is Claim 4.1 (exact disentangling from a rank bound).
--
--   Let $n\ge 1$ and $d\ge 2$, and let $\rho=|\psi\rangle\langle\psi|$ be a pure $n$-qudit state, $|\psi\rangle\in(\mathbb C^d)^{\otimes n}$ with $\langle\psi|\psi\rangle=1$. Let $S\subseteq[n]$ and suppose that
--   $$
--   \operatorname{rank}(\rho_S)=R,\qquad \rho_S=\operatorname{tr}_{[n]\setminus S}\,|\psi\rangle\langle\psi| .
--   $$
--   For a set $A\subseteq S$, a unitary $U$ on the qudits of $S$ disentangles $A$ for $\rho$ when
--   $$
--   (U\otimes I_{[n]\setminus S})|\psi\rangle=|0^{|A|}\rangle_A\otimes|\nu\rangle_{[n]\setminus A}
--   $$
--   for some state $|\nu\rangle$ on the remaining $n-|A|$ qudits; equivalently $U\rho U^\dagger=|0^{|A|}\rangle\langle 0^{|A|}|_A\otimes\sigma_{[n]\setminus A}$ with $\sigma=|\nu\rangle\langle\nu|$, Eq. (4.2). Then:
--
--   1. For every integer $0\le a\le |S|-\lceil\log_d R\rceil$ and every choice of $a$ qudits $A\subseteq S$, there is a unitary supported on $S$ that disentangles $A$ for $\rho$ (Eq. (4.4)).
--   2. In particular one can disentangle $\max\{|S|-\lceil\log_d R\rceil,0\}$ qudits in $S$ (Eq. (4.5)).
--
--   The claim converts a Schmidt-rank bound across $S\,|\,[n]\setminus S$ into an exact compression: a state of Schmidt rank $R$ only needs $\lceil\log_d R\rceil$ qudits of $S$, and the rest can be rotated to $|0\rangle$. Combined with the cut rank bound of Claim 2.2 it yields Corollary 4.2.
--
--   **Formalization Note** States are vectors $\psi:(\mathrm{Fin}\,n\to\mathrm{Fin}\,d)\to\mathbb C$, $\rho_S$ is `ptrace S (vecMulVec ψ (star ψ))`, and $U\otimes I$ is `embedOp S U` for $U$ in the unitary group on configurations of $S$. Disentangling is stated in the vector form (4.8): $(U\otimes I)\psi$ is supported on configurations that vanish on $A$, where it equals a unit vector $\nu$ of the configuration outside $A$. The condition $a\le|S|-\lceil\log_d R\rceil$ is written $|A|+\lceil\log_d R\rceil\le|S|$, with $\lceil\log_d R\rceil$ as `⌈Real.logb d R⌉₊`; the truncated difference in part 2 is the maximum with $0$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1106.pdf), pp. 28–29, Claim 4.1, Eqs. (4.2)–(4.8)

import Mathlib
import Definitions.hex_7e.hex_77.Def_AgnosticTNS_embedOp
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
open Matrix

namespace AgnosticTNS.Aux.S4
theorem claim_4_1 {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ψ : (Fin n → Fin d) → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (S : Finset (Fin n)) (R : ℕ)
    (hR : (ptrace S (vecMulVec ψ (star ψ))).rank = R) :
    (∀ A ⊆ S, A.card + ⌈Real.logb d R⌉₊ ≤ S.card →
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0) ∧
    ∃ A ⊆ S, A.card = S.card - ⌈Real.logb d R⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by sorry
end AgnosticTNS.Aux.S4
