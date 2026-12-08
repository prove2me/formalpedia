-- Prove2me | Theorems.hex_fe.hex_b2.Thm_BipartiteQS_Purification_proposition_3_18
-- name    : BipartiteQS.Purification.proposition_3_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:35.738587+00:00
-- url     : https://prove2.me/theorems/feb290f1-d7dd-568e-bb1f-4fb6182e11e8
-- title:
--   Proposition 3.18: for states supported on the symmetric or antisymmetric subspace, $E_{LOq}=E_P^\infty=E_P=S(\rho_A)$, and $E_P$ is additive on tensor products of such states
-- statement:
--   Let $\rho_{AB}$ be a state on $\mathbb C^d\otimes\mathbb C^d$ whose support lies entirely within the symmetric or entirely within the antisymmetric subspace. Then
--   $$E_{LOq}(\rho_{AB})=E_P^\infty(\rho_{AB})=E_P(\rho_{AB})=S(\rho_A),$$
--   where $E_P^\infty(\rho)=\lim_{n\to\infty}E_P(\rho^{\otimes n})/n$ and the limit exists. Moreover, let $\rho'_{AB}$ be another such state, on $\mathbb C^{d'}\otimes\mathbb C^{d'}$ and supported on the symmetric or the antisymmetric subspace. Then $E_P(\rho_{AB}\otimes\rho'_{AB})=E_P(\rho_{AB})+E_P(\rho'_{AB})$, where the tensor product is cut as $AA'|BB'$.
--
--   Here $E_P(\rho)=\min S(AE)$ over all extensions $\rho_{ABE}$ of $\rho$ (equivalently, $\min S(AA')$ over all purifications $|\psi\rangle_{AA'BB'}$). $E_{LOq}$ is the entanglement cost under local operations assisted by a sublinear amount of quantum communication. Entropies are in bits.
--
--   The general identity $E_{LOq}=E_P^\infty$ ([THLD02] Theorem 2) is an Open goal on the platform (`EntPurification.theorem_2`). It is not restated here; this item asserts the value $S(\rho_A)$ of each quantity for the states above.
--
--   Differences from the source:
--   - encoding: $E_P=\min_{\rho_{ABE}}S(AE)$ → the published `EntPurification.Ep`, the infimum of $S(BB')$ over purifications $\psi\in\mathcal H_{AA'}\otimes\mathcal H_{BB'}$ with arbitrary finite $A',B'$; reason: the thesis states the equivalence with purifications (p. 105), $S(BB')=S(AA')$ for pure states, and the infimum is attained
--   - reading: Table 3.1 / p. 94 print $E_{LOq}=\lim_{\epsilon\to0}\inf_{\Lambda\in LOq}\{\frac mn\mid\delta(\Lambda(P_{\psi^-}^{\otimes n}),\rho^{\otimes m})\le\epsilon\}$ → the published `EntPurification.ELOq` of [THLD02]: singlets consumed per copy produced, $o(n)$ qubits of two-way communication, accuracy in Bures distance, values in $[0,\infty]$; reason: a cost counts singlets per copy ($n/m$ in the printed notation); the thesis cites [THLD02] for the definition; the Bures and trace distances give the same limit $\epsilon\to0$ (Fuchs–van de Graaf)
--   - encoding: $E_P^\infty=E_P$ → the sequence $E_P(\rho^{\otimes n})/n$ tends to $E_P(\rho)$; reason: asserts both that the regularisation exists and its value
--   - encoding: $E_{LOq}=E_P^\infty=E_P=S(\rho_A)$ → $E_{LOq}(\rho)=S(\rho_A)$ (as an element of $[0,\infty]$), $E_P^\infty(\rho)=E_P(\rho)$, $E_P(\rho)=S(\rho_A)$; reason: the same chain of equalities
--   - encoding: support entirely within $\mathcal H_{\rm sym}$ / $\mathcal H_{\rm anti}$ → $P_{\rm sym}\rho=\rho$ / $P_{\rm anti}\rho=\rho$; reason: equivalent for positive semidefinite $\rho$
--   - generalization: "another such state $\rho'$" → $\rho'$ on $\mathbb C^{d'}\otimes\mathbb C^{d'}$ for any $d'$, with its own choice of symmetric or antisymmetric support independent of $\rho$; reason: specializes to $d'=d$; the proof (p. 118) treats a symmetric or antisymmetric state tensored with a symmetric or antisymmetric state
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 3.18, p. 117

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq
import Definitions.hex_4d.hex_52.Def_BipartiteQS_Purification_Basic

/-!
Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, Proposition 3.18, p. 117 (PDF 144).
-/

open Filter Topology
open scoped ENNReal

namespace BipartiteQS.Purification

open EntPurification

/-- **Proposition 3.18.** For every state `ρ_{AB}` on `ℂ^d ⊗ ℂ^d` with support entirely within the
symmetric or the antisymmetric subspace,
`E_LOq(ρ) = E_P^∞(ρ) = E_P(ρ) = S(ρ_A)`; that is, `E_LOq(ρ) = S(ρ_A)`, the sequence
`E_P(ρ^{⊗n})/n` converges to `E_P(ρ)`, and `E_P(ρ) = S(ρ_A)`. Moreover, for every other such state
`ρ'` (on `ℂ^{d'} ⊗ ℂ^{d'}`, symmetric or antisymmetric), `E_P(ρ ⊗ ρ') = E_P(ρ) + E_P(ρ')` across
the cut `AA' | BB'`. -/
theorem proposition_3_18 {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hsupp : SupportedOnSym ρ ∨ SupportedOnAnti ρ) :
    ELOq ρ = ENNReal.ofReal (S (margA ρ)) ∧
    Tendsto (fun n : ℕ => Ep (tensorPow ρ n) / n) atTop (𝓝 (Ep ρ)) ∧
    Ep ρ = S (margA ρ) ∧
    ∀ (d' : ℕ) (ρ' : Matrix (Fin d' × Fin d') (Fin d' × Fin d') ℂ),
      WildeQIT.IsDensityOperator ρ' → (SupportedOnSym ρ' ∨ SupportedOnAnti ρ') →
        Ep (tensorBip ρ ρ') = Ep ρ + Ep ρ' := by sorry

end BipartiteQS.Purification
