-- Prove2me | Theorems.hex_f5.hex_41.Thm_OptLindbladSim_proposition_6_2
-- name    : OptLindbladSim.proposition_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:59:46.409048+00:00
-- url     : https://prove2.me/theorems/f541b440-c745-598e-8233-e18cb207af0c
-- title:
--   Proposition 6.2 — polynomial bound ‖F_q(S_11)‖ ≤ (C_0τ/q)^q for αδ ≤ 1/2, J ≥ 8q, q ≥ C_0τ, with C_0 = 165888e
-- statement:
--   With $C_0=165888e$: for every $J$, $t\ge0$, $\alpha_H,\alpha_B>0$, $\delta=t/J$, $\tau=(\alpha_H+\alpha_B^2)t$, every integer $q\ge1$ with $\alpha\delta\le1/2$, $J\ge8q$ and $q\ge C_0\tau$, and every oracle pair satisfying (4)-(5), the private block $S_{11}$ of the transducer (65) satisfies $\|F_q(S_{11})\|\le(C_0\tau/q)^q$ (78), $F_q=(p/2)^{2q}$, $p(\zeta)=\zeta^2(1+\zeta^2)$.
--
--   Differences from the source:
--   - reading: "there is a universal constant C_0" → C_0 := 165888e (OptLindbladSim.C0), the same constant in Propositions 6.2, 6.4, A.3, Lemma 7.2 and η_q; reason: decision D3: the proof of Proposition 6.2 (p. 58) takes C = 8e and "C_0 ≥ 20736C"; a fixed value implies the printed existence and lets the later items name the same C_0
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
--   - encoding: F_q(S_11) → Polynomial.aeval S_11 (F_q) with F_q ∈ ℝ[ζ]; reason: polynomial evaluation at a matrix
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Proposition 6.2, p. 26

import Definitions.hex_49.hex_aa.Def_OptLindbladSim_PrivateBlock
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Proposition 6.2 (Polynomial bound), arXiv:2609.18757v2, p. 26, with the universal constant
`C_0 = 165888e` of its proof (p. 58): for every positive integer `q` with `αδ ≤ 1/2`, `J ≥ 8q` and
`q ≥ C_0τ` (`δ = t/J`, `τ = αt`), and every oracle pair satisfying (4)-(5),
`‖F_q(S_11)‖ ≤ (C_0τ/q)^q` (78). -/
theorem proposition_6_2 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (oH : AH) (oB : AB)
    (t αH αB : ℝ) (ht : 0 ≤ t) (hαH : 0 < αH) (hαB : 0 < αB) (q : ℕ) (hq : 1 ≤ q)
    (hαδ : alphaTot αH αB * (t / J) ≤ 1 / 2) (hJq : 8 * q ≤ J)
    (hqτ : C0 * (alphaTot αH αB * t) ≤ q)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    spectral (Polynomial.aeval (S11 J oH oB (t / J) αH αB UH UB) (FPoly q)) ≤
      (C0 * (alphaTot αH αB * t) / q) ^ q := by sorry

end OptLindbladSim
