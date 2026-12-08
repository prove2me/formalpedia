-- Prove2me | Theorems.hex_df.hex_d5.Thm_BipartiteQS_Purification_proposition_3_23
-- name    : BipartiteQS.Purification.proposition_3_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:36.390478+00:00
-- url     : https://prove2.me/theorems/dfd5e0f1-2838-5617-8169-4809dbcd6ca3
-- title:
--   Proposition 3.23 (corrected: $\mathcal C$ closed under tensor products, partial traces, relabellings): $E_R^{\mathcal C\infty}$, $E_R^{PPT\infty}$, $E_R^\infty$ are As Cont
-- statement:
--   1. Let $\mathcal C$ be a family of sets of states, one set $\mathcal C_{A,B}$ for every finite bipartite system $A\otimes B$. Suppose each $\mathcal C_{A,B}$ is convex and contains the maximally mixed state, and $\mathcal C$ is closed under tensor products across $AA'|BB'$, under local partial traces $\operatorname{Tr}_{A'B'}$, and under relabelling of local bases. Then the regularised relative entropy of entanglement $E_R^{\mathcal C\infty}(\rho)=\lim_nE_R^{\mathcal C}(\rho^{\otimes n})/n$ exists for every state and satisfies As Cont: there is a function $\delta(\epsilon)$ with $\delta(\epsilon)\to0$ for $\epsilon\to0$ such that for all states with $\|\rho-\sigma\|_1\le\epsilon$,
--   $$|E_R^{\mathcal C\infty}(\rho)-E_R^{\mathcal C\infty}(\sigma)|\le\delta(\epsilon)\log d,$$
--   where $d$ is the dimension of the system supporting $\rho$ and $\sigma$.
--   2. In particular, $E_R^{PPT\infty}$ and $E_R^\infty=E_R^{Sep\infty}$ are asymptotically continuous.
--
--   Here $E_R^{\mathcal C}(\rho)=\inf_{\sigma\in\mathcal C_{A,B}}S(\rho\|\sigma)$, logarithms are base 2, and $\|X\|_1=\operatorname{Tr}|X|$.
--
--   Differences from the source:
--   - correction: "a convex set $\mathcal C$ that includes the maximally mixed state" → a family $\mathcal C_{A,B}$ over all finite bipartite systems, each convex, made of states and containing $\mathbb 1/(|A||B|)$, and closed under tensor products, local partial traces $\operatorname{Tr}_{A'B'}$ and relabelling of local bases; reason: $E_R^{\mathcal C\infty}$ evaluates $E_R^{\mathcal C}$ on $\rho^{\otimes n}$ in every dimension, so $\mathcal C$ must be given in all of them. The proof (p. 121) uses three more facts. Step i), "since the partial trace operation is an LOCC operation the RHS can only decrease", needs closure under partial traces. Step ii), the subadditivity $E_R(\rho^{\otimes N})\le E_R(\rho^{\otimes(N-k)})+kE_R(\rho)$, needs closure under tensor products. Grouping the terms of $\gamma^{\otimes N}$ as $\rho^{\otimes(N-k)}\otimes\tilde\rho^{\otimes k}$ needs invariance under permuting copies. The excluded families are those lacking these closures; $S_{\rm PPT}$ and $S_{\rm Sep}$ have them, so the "in particular" clause is unaffected. Without the closures the printed proof does not go through; no counterexample is known.
--   - reading: "$d$ is the dimension of the system supporting $\rho$ and $\sigma$" → $d=|A|\cdot|B|$, the dimension of $A\otimes B$; reason: $\rho,\sigma$ are bipartite states on $A\otimes B$
--   - encoding: $\delta(\epsilon)\to0$ → a function $\delta:\mathbb R\to\mathbb R$, fixed before the system, tending to $0$ as $\epsilon\to0^+$; reason: As Cont's constant is uniform over all dimensions
--   - encoding: $E_R^{\mathcal C\infty}=\lim_n\ldots$ → existence of the limit for every state is part of the conclusion; reason: the regularisation as a limit
--   - encoding: $E_R^{\mathcal C}=\min_{\sigma\in S_{\mathcal C}}S(\rho\|\sigma)$ → infimum in $[0,\infty]$, with $S(\rho\|\sigma)=+\infty$ when $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$; reason: standard convention; the infimum is finite here because the maximally mixed state is in $\mathcal C$
--   - encoding: $S_{\rm Sep}$, $S_{\rm PPT}$ → finite convex combinations of product states; states with positive semidefinite partial transpose on $B$ (p. 102); reason: the standard definitions
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 3.23, p. 120

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic
import Definitions.hex_4d.hex_52.Def_BipartiteQS_Purification_Basic
import Definitions.hex_73.hex_c0.Def_BipartiteQS_Purification_RelEnt

/-!
Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, Proposition 3.23, pp. 120–121 (PDF 147–148).
-/

namespace BipartiteQS.Purification

/-- **Proposition 3.23** (corrected: the family `C` must also be closed under tensor products,
local partial traces and local relabellings, which the proof uses).
1. For every family `C` of convex sets of states that contain the maximally mixed state and that
   is closed under tensor products, local partial traces and relabellings of local bases, the
   regularised relative entropy of entanglement `E_R^{C∞}` exists and is asymptotically
   continuous: there is `δ(ε) → 0` (as `ε → 0⁺`) with
   `|E_R^{C∞}(ρ) − E_R^{C∞}(σ)| ≤ δ(ε) log₂ d` for all states with `‖ρ − σ‖₁ ≤ ε`,
   `d` the dimension of the bipartite system.
2. In particular `E_R^{PPT∞}` and `E_R^∞ = E_R^{Sep∞}` are asymptotically continuous. -/
theorem proposition_3_23 :
    (∀ C : StateFamily, IsAdmissibleFamily C → IsAsContReg C) ∧
    IsAsContReg pptStates ∧ IsAsContReg sepStates := by sorry

end BipartiteQS.Purification
