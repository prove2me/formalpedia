-- Prove2me | Theorems.hex_dd.hex_aa.Thm_ObfArbQC_theorem_3_7
-- name    : ObfArbQC.theorem_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:17.224149+00:00
-- url     : https://prove2.me/theorems/ddaa39a4-169a-5e54-bc6d-87c6ba0df444
-- title:
--   Theorem 3.7: sPRU(D) is a statistical strong PRU for approximate $\Pi^{\mathsf{eq}}$-restricted 2-designs
-- statement:
--   Let $d\ge1$ and let $\mathfrak D$ be a probability distribution over $\mathcal U(d)$ that is a $\frac{1}{d(d+1)}$-approximate $\Pi^{\mathsf{eq}}$-restricted unitary 2-design (Definition 3.6, both (3) and (4)), where $\Pi^{\mathsf{eq}}=\sum_{x\in[d]}|x,x\rangle\langle x,x|$. Then for every $t$ and every $t$-query oracle adversary $\mathcal A$ with forward and inverse queries in any order,
--   $$\Big|\Pr_{\mathcal O\leftarrow\mathsf{sPRU}(\mathfrak D)}\big[1\leftarrow\mathcal A^{\mathcal O,\mathcal O^\dagger}\big]-\Pr_{\mathcal O\leftarrow\mu^{\mathsf{Haar}}_d}\big[1\leftarrow\mathcal A^{\mathcal O,\mathcal O^\dagger}\big]\Big|\le\frac{18\,t(t+1)}{d^{1/8}}.$$
--
--   This relaxes the exact 2-design requirement of [MH25, Theorem 3.4]: only the twirl of the single operator $\Pi^{\mathsf{eq}}$ needs to be close to its Haar value. It is the statistical core of the subspace-preserving strong PRU (Theorem 3.16).
--
--   **Formalization Note** The adversary is computationally unbounded with arbitrary workspace; $\mathfrak D$ is any Borel probability measure on $\mathcal U(d)$ and $\mathsf{sPRU}(\mathfrak D)$ is written as an expectation. For $d=0$ no adversary exists (there is no density operator on an empty register).
--
--   Differences from the source:
--   - reading: t-query oracle adversary with queries in any order → adversary with arbitrary initial state, workspace and unitaries, a fixed sequence of t forward/inverse query directions and a final two-outcome measurement; reason: the purified query model of [MH25]; intermediate measurements are deferred
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Theorem 3.7, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Theorem 3.7** (arXiv:2601.08969v2, p. 15): if `𝔇` is a `1/(d(d+1))`-approximate
`Π^eq`-restricted unitary 2-design over `U(d)`, then for every `t`-query oracle adversary with forward
and inverse queries in any order,
`|Pr_{O ← sPRU(𝔇)}[1 ← A^{O,O†}] − Pr_{O ← μ^Haar_d}[1 ← A^{O,O†}]| ≤ 18 t (t+1) / d^{1/8}`. -/
theorem theorem_3_7 (d t : ℕ) (D : Measure (UGrp (Fin d))) [IsProbabilityMeasure D]
    (hD : IsApproxRestricted2Design D (piEq d) (1 / ((d : ℝ) * ((d : ℝ) + 1))))
    (A : QAdv (Fin d) t) :
    |sPRUExp D A.acceptU - ∫ O : UGrp (Fin d), A.acceptU (O : Op (Fin d)) ∂(haarU (Fin d))| ≤
      18 * (t : ℝ) * ((t : ℝ) + 1) / (d : ℝ) ^ ((1 : ℝ) / 8) := by sorry

end ObfArbQC
