-- Prove2me | Theorems.hex_f3.hex_44.Thm_CoupledLayerCodes_balanced_coupled_layer_well_defined
-- name    : CoupledLayerCodes.balanced_coupled_layer_well_defined
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:51.419594+00:00
-- url     : https://prove2.me/theorems/f3449137-2030-5ec4-b8f6-5094bf41d5e8
-- title:
--   The balanced coupled-layer code is well defined: the terms $A(e,\tilde f)$ of Eq. (11) and $B(h_t,\tilde q_2)$ pairwise commute
-- statement:
--   Let $\mathcal H=\langle h_t\rangle$ on $Q_1$ and $\mathcal F=\langle f_s\rangle$ on $Q_2$ be Pauli stabilizer codes (arbitrary, possibly infinite and non-CSS), each $f_s$ of a pure Pauli type $\tau(f_s)$, with a group $G$ acting from the right on $\mathcal H$ and from the left on $\mathcal F$, freely permuting the qubits and the stabilizers, combined with a common transversal single-qubit Clifford ($U_gU_h=U_{gh}$). Choose representatives $\tilde q_2$ of $G\backslash Q_2$ and $\tilde f$ of $G\backslash\mathcal F$ ($q_2=g_{q_2}\cdot\tilde q_2$, $f=\mathcal U_{g_f}(\tilde f)$), and for each $\tilde f$ excitations $e(\tilde f)$ of type $\tau(\tilde f)$ with mutually disjoint supports freely permuted by $G$ and an algebra-preserving map $\Gamma^{(\tilde f)}$ on $\langle h_t,e(\tilde f)\rangle$. Then:
--   1. the code-switching terms $A(e,\tilde f)=\Gamma^{(\tilde f)}(e)\prod_{q_2\in\tilde f}\mathcal U_{g_{q_2}}(e^{(\tilde q_2)})$ of Eq. (11) pairwise commute, for all representatives $\tilde f,\tilde f'$ (equal or different) and all $e\in\mathcal E^{(\tilde f)}$, $e'\in\mathcal E^{(\tilde f')}$, so the code switching is well defined (Appendix C);
--   2. the kept terms $B(h_t,\tilde q_2)=h_t^{(\tilde q_2)}\prod_{f\ni\tilde q_2}\Gamma^{(\tilde f)}(\mathcal U_{g_f}(h_t))$ lie in $\mathcal S_0$, commute with every $A(e,\tilde f)$ ($\mathrm{sgn}(A(e,\tilde f),B(h_t,\tilde q_2))=1$) and with each other;
--   3. hence $\mathcal S\supseteq\langle A(e,\tilde f),B(h_t,\tilde q)\rangle$, the stabilizer group of the balanced coupled-layer code.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "G freely permutes qubits and supports of stabilizers"; f ↦ 𝒰_g(f), h_t ↦ 𝒰_g(h_t) → free actions on the qubits of both codes and on the stabilizers of ℱ; the generators of ℋ and ℱ are G-indexed families with h_{t·g} = 𝒰_g(h_t), f_{g·s} = 𝒰_g(f_s); reason: Γ^{(f̃)}(𝒰_{g_f}(h_t)) is only defined when 𝒰_{g_f}(h_t) is a generator of 𝒜^{(f̃)}
--   - reading: "the supports of e(f̃) … mutually disjoint and freely permuted by G" → IsExcFamily: non-identity operators, pairwise disjoint supports, the family of supports G-stable with Supp(e) · g = Supp(e) only for g = 1; reason: an excitation is not the identity; see Lemma 4
--   - reading: products ∏_{f ∋ q̃₂} over all stabilizers of ℱ containing q̃₂; qubit sets possibly infinite (G = ℤ examples) → every qubit of Q₂ lies in finitely many stabilizers of ℱ (the data list them), every operator has finite support; reason: candidate assumption recorded in the brief: otherwise B(h_t, q̃₂) is an infinite product and not a Pauli operator; finite Q₁, Q₂, G are a special case
--   - reading: Appendix C writes out Lemma 6's commutation for two group elements in 𝒦 and calls more "completely analogous" → pairwise commutation is stated for all e, e′, f̃, f̃′, with any number of group elements; reason: the claim of the paper is the general one
--   - encoding: the total Hilbert space (Q₁ ⊗ (G\Q₂)) ⊕ (⊕_{f̃} Q^{(f̃)}) → (Q₁ × Q₂) ⊕ (Σ_s Q^{(s)}), of which only the layers of representatives q̃₂ and the auxiliary systems of representatives f̃ carry operators; reason: the unused qubits carry the identity in every term
--   - generalization: G "freely permutes" the supports of the stabilizers of ℋ → no freeness is assumed for the action on the generators of ℋ (only on the qubits of both codes and on the stabilizers of ℱ); reason: an action that is free on the generators of ℋ is a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Balanced coupled-layer code is well defined (Sec. VII, Eq. (11), Appendix C), p. 25

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

namespace CoupledLayerCodes

/-- **The balanced coupled-layer code is well defined** (arXiv:2608.10069v1, Sec. VII, Eq. (11),
p. 25, and Appendix C, pp. 37–42). For valid balanced coupled-layer data (Sec. VII):
1. the code-switching terms `A(e, f̃) = Γ^{(f̃)}(e) ∏_{q₂ ∈ f̃} 𝒰_{g_{q₂}}(e^{(q̃₂)})` of Eq. (11) pairwise
   commute, for all representatives `f̃, f̃'` (equal or different) and all `e ∈ ℰ^{(f̃)}`,
   `e' ∈ ℰ^{(f̃')}`, so the code switching is well defined;
2. the kept terms `B(h_t, q̃₂) = h_t^{(q̃₂)} ∏_{f ∋ q̃₂} Γ^{(f̃)}(𝒰_{g_f}(h_t))` lie in `𝒮₀` and commute with
   every `A(e, f̃)` (`sgn(A(e, f̃), B(h_t, q̃₂)) = 1`), and pairwise commute;
3. hence `𝒮 ⊇ ⟨A(e, f̃), B(h_t, q̃)⟩`, the stabilizer group of the balanced coupled-layer code. -/
theorem balanced_coupled_layer_well_defined {G Q1 Q2 T S : Type} [Group G]
    (D : BCLData G Q1 Q2 T S) (hD : D.IsValid) :
    (∀ (s s' : S) (i : D.E s) (i' : D.E s'), D.repS s = s → D.repS s' = s' →
      symp (D.A s i) (D.A s' i') = 0) ∧
    (∀ (s : S) (i : D.E s) (t : T) (q : Q2), D.repS s = s → D.rep2 q = q →
      symp (D.A s i) (D.B t q) = 0) ∧
    (∀ (t t' : T) (q q' : Q2), D.rep2 q = q → D.rep2 q' = q' →
      symp (D.B t q) (D.B t' q') = 0) ∧
    (∀ (t : T) (q : Q2), D.rep2 q = q → D.B t q ∈ D.S0) ∧
    D.group ≤ D.switched := by sorry

end CoupledLayerCodes
