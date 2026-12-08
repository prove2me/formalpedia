-- Prove2me | Theorems.hex_f1.hex_6e.Thm_TomamichelThesis_UCR_theorem_7_1
-- name    : TomamichelThesis.UCR.theorem_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:49.798483+00:00
-- url     : https://prove2.me/theorems/f16ea5c2-8c49-5f06-ac12-b7ed9f96844c
-- title:
--   Theorem 7.1 (UCR) — H_min(X|B) + H_max(Y|C) ≥ log 1/c(X,Y) for pure ρ_ABC
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H_{ABC})$ be pure and $\mathcal X=\{M_x\}$, $\mathcal Y=\{N_y\}$ two POVMs on $\mathcal H_A$. Then
--   $$H_{\min}(X|B)_\rho+H_{\max}(Y|C)_\rho\ge\log\frac1{c(\mathcal X,\mathcal Y)}.$$
--   The post-measurement states are $\rho_{XB}=\sum_x|x\rangle\langle x|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}\rho_{ABC}\sqrt{M_x})$ and $\rho_{YC}=\sum_y|y\rangle\langle y|\otimes\operatorname{tr}_{AB}(\sqrt{N_y}\rho_{ABC}\sqrt{N_y})$ (marginals of (7.6), (7.7)); $c(\mathcal X,\mathcal Y)=\max_{x,y}\|\sqrt{M_x}\sqrt{N_y}\|_\infty^2$ (Definition 7.1). Logarithms are binary.
--
--   Differences from the source:
--   - encoding: $\rho$ pure → `IsPure ρ`: $\rho=|\psi\rangle\langle\psi|$ for a vector $\psi$ (`Matrix.vecMulVec ψ (star ψ)`); reason: a pure (rank-one) positive operator is $|\psi\rangle\langle\psi|$; with $\rho\in\mathcal S_\le$, $0<\|\psi\|^2\le1$; same instances
--   - encoding: $\max_{x,y}$ in the overlap (Definition 7.1) → iterated real `⨆` over the finite outcome types; reason: the outcome sets are finite and nonempty (a POVM on a nonzero space has an outcome), so the iterated supremum is the maximum
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Theorem 7.1, p. 110

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Theorem 7.1** (UCR), arXiv:1203.2142v2, p. 110. Let `ρ ∈ S≤(H_ABC)` be pure and
`X = {M_x}`, `Y = {N_y}` two POVMs on `H_A`. Then the post-measurement states (7.6) and (7.7)
satisfy `H_min(X|B)_ρ + H_max(Y|C)_ρ ≥ log 1/c(X, Y)` (binary logarithm). -/
theorem theorem_7_1 {a b c x y : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype x] [Fintype y]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq x] [DecidableEq y]
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ) (hpure : IsPure ρ)
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (hM : IsPOVM M) (hN : IsPOVM N) :
    Hmin (postXB M ρ) + Hmax (postYC N ρ) ≥ Real.logb 2 (1 / overlap M N) := by sorry

end TomamichelThesis.UCR
