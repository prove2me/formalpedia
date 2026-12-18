-- Prove2me | Theorems.hex_e7.hex_c2.Thm_ChainMapHierarchy_theorem_III_28
-- name    : ChainMapHierarchy.theorem_III_28
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:14.251361+00:00
-- url     : https://prove2.me/theorems/e7c26fa3-2da2-5d04-88a3-f4a0f27da624
-- title:
--   Theorem III.28 — block off-diagonal $0$-cycles of $[C^\bullet,C^\bullet]$ give intra-block logical CNOT circuits
-- statement:
--   Let $C$ be a based chain complex over $\mathbb F_2$ with a logical basis, and let $\varphi$ be a $0$-cycle of $[C^\bullet,C^\bullet]$ whose component $\varphi_0$ is block off-diagonal: controls and targets are disjoint. Then the circuit $V^\varphi_{CNOT}=\prod_{e\in B_C(C_0)}\mathrm{CNOT}_{e,\varphi_0(e)}$ of Eq. (116) satisfies
--   $$[V^\varphi_{CNOT},X_a]_{\rm grp}=X_{\varphi(a)}\quad\text{for every }a\in C^0,\qquad[V^\varphi_{CNOT},Z_b]_{\rm grp}=Z_{\varphi^{\mathsf T}(b)}\quad\text{for every }b\in C_0$$
--   (Eq. (118)). Consequently it preserves the code space and acts on it as a product of logical CNOTs, $|\bar s\rangle\mapsto|\overline{s+\Phi_*s}\rangle$, with $\Phi_*$ the induced map on $H^0(C)$ in the logical basis.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - reading: "whose action is a product of CNOTs on logical qubits" → the logical action is $\bar s\mapsto\overline{s+\Phi_*s}$; reason: an invertible linear map of the logical labels is a product of logical CNOTs, and the proof (Eq. (118)) identifies it with $\varphi_*$ on $H^0$
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.28, p. 32 (restated p. 60)

import Mathlib
import Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.28** (Intra-block logical CNOT gates), arXiv:2609.02999v1, p. 32 (restated
p. 60).

Let `C` be a based chain complex over `𝔽₂` with logical basis `LB` and `φ` a `0`-cycle of
`[C^•, C^•]` whose component `φ_0` is block off-diagonal. Then the circuit `V^φ_CNOT` of Eq. (116)
satisfies `[V^φ_CNOT, X_a] = X_{φ(a)}` for every `0`-cochain `a` and `[V^φ_CNOT, Z_b] = Z_{φᵀ(b)}`
for every `0`-chain `b` (Eq. (118)). Consequently it preserves the code space and acts on it as a
product of logical CNOTs: `|s̄⟩ ↦ |s̄ + Φ_* s⟩`, with `Φ_*` the induced map on `H^0(C)` in the logical
basis. -/
theorem theorem_III_28 (C : F2Complex) (hC : C.IsChainComplex) (LB : LogicalBasis C)
    (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (hoff : BlockOffDiagonal C φ) :
    (∀ a : C.Qubit → ZMod 2,
      grpComm (vCNOT C φ) (xOp a) = xOp (fun e' => ∑ e : C.Qubit, φ (e.1, e'.1) * a e)) ∧
    (∀ b : C.Qubit → ZMod 2,
      grpComm (vCNOT C φ) (zOp b) = zOp (fun e => ∑ e' : C.Qubit, φ (e.1, e'.1) * b e')) ∧
    Preserves (vCNOT C φ) C.codeSpace ∧
    ∀ s : Fin LB.k → ZMod 2,
      vCNOT C φ *ᵥ logState LB s = logState LB (s + fun β => ∑ α, logCNOT LB LB φ β α * s α) := by sorry

end ChainMapHierarchy
