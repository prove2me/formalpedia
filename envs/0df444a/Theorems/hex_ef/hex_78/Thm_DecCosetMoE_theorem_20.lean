-- Prove2me | Theorems.hex_ef.hex_78.Thm_DecCosetMoE_theorem_20
-- name    : DecCosetMoE.theorem_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:46.902537+00:00
-- url     : https://prove2.me/theorems/ef78e04b-e723-5c66-98f0-164d3f6d00d7
-- title:
--   Theorem 20 (Decisional Coset Monogamy)
-- statement:
--   For every $n\ge1$ and every triplet of computationally unbounded adversaries — a quantum channel $\Phi_A$ from the $2n$ qubits of the coset state to registers $R_1\otimes R_2$ of arbitrary finite dimension, and binary POVMs $\{B^{u,v}_b\}$ on $R_1$, $\{C^{u,v}_b\}$ on $R_2$ indexed by the pair $(u,v)$ — the probability that $b_B=b_C=\langle u,t\rangle+\langle v,s\rangle$ in Decisional-Coset-MOE (uniform $n$-dimensional $A\le\mathbb F_2^{2n}$, uniform $s,t\in\mathbb F_2^{2n}$, $|A_{s,t}\rangle$ split by $\Phi_A$, then uniform $u\in A\setminus\{0\}$, $v\in A^\perp\setminus\{0\}$ revealed to both) is at most
--   $$\frac12+\frac12\sqrt{\frac{2^{2n}}{(2^{2n}-1)(2^{2n-1}-1)}}.$$
--
--   Differences from the source:
--   - reading: n = n(λ) a polynomial (the experiment samples from A∖{0}, A^⊥∖{0}) → n ≥ 1; reason: for n = 0 the sampling sets are empty and the experiment is undefined; every λ is covered through its n
--   - encoding: arbitrary finite-dimensional Hilbert spaces H_B, H_C → ℂ^{dB}, ℂ^{dC} for arbitrary dB, dC (index types Fin dB, Fin dC); reason: every finite-dimensional space is isomorphic to some ℂ^d; no instance changes
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 20, p. 63

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Theorem 20 (Decisional Coset Monogamy)** (arXiv:2608.18841v2, Theorem 20, p. 63). For every
`n ≥ 1` and every triplet of computationally unbounded adversaries `A_moe = (A, B, C)` — a
quantum channel `Φ_A` from the `2n` qubits of the coset state to registers `R1 ⊗ R2` of arbitrary
finite dimension, and binary POVMs of `B` on `R1` and `C` on `R2` depending on the pair `(u, v)`
they receive — the probability that `b_B = b_C = ⟨u, t⟩ + ⟨v, s⟩` in Decisional-Coset-MOE
(Definition 38: uniform `n`-dimensional `A ≤ 𝔽₂^{2n}`, uniform `s, t`, uniform `u ∈ A ∖ {0}`,
`v ∈ A^⊥ ∖ {0}`) is at most `1/2 + (1/2)·√(2^{2n} / ((2^{2n} − 1)(2^{2n−1} − 1)))`. -/
theorem theorem_20 (n : ℕ) (hn : 1 ≤ n) (Adv : MoEAdv n) (hAdv : Adv.Valid) :
    dcmoeWin Adv ≤ 1 / 2 + epsDCMOE n := by sorry

end DecCosetMoE
