-- Prove2me | Theorems.hex_dd.hex_a7.Thm_WeldedTreeHard_theorem_3_7
-- name    : WeldedTreeHard.theorem_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:38.695526+00:00
-- url     : https://prove2.me/theorems/dda78562-6dd3-57f8-9768-e122cedda50a
-- title:
--   Theorem 3.7 — a purification of the welded-trees oracle intertwined with cpWT up to O(t²/N^{1/8})
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n$ and every welded tree with a proper coloring there are a finite register $P$ with initial state $|p_0\rangle$, an oracle $cmfWT$ on $X\otimes Y\otimes P$ and an isometry $I_P:H(P)\to H(P)\otimes H(I)$ with $I_P|p_0\rangle=|p_0\rangle|\perp\rangle_I$ such that for every algorithm $\mathcal A$ with $t\ge1$ queries: (i) $\mathrm{Tr}_P\,\rho(|\psi^{(cmfWT)}_{A,t}\rangle)=\rho^{(O(wt))}_A=\mathbb E_{\sigma}\rho(|\psi^{(O^{(wt)}_\sigma)}\rangle)$ ($\sigma_{label}\sim S^{(0)}_M$, $\sigma_{edg}\sim S_{edg}$), i.e. $|\psi^{(cmfWT)}_{A,t}\rangle$ purifies $\rho^{(O(wt))}_A$; (ii) $\|(I_P\,cmfWT-cpWT\,I_P)|\psi^{(cmfWT)}_{A,t}\rangle\|\le C\,t^2/N^{1/8}$.
--
--   Differences from the source:
--   - reading: "an intertwiner I_P : H(P) → H(P) ⊗ H(I)" → an isometry with I_P|p₀⟩ = |p₀⟩|⊥⟩_I; reason: the notion of Lemma 2.9 (pp. 11-12) and of the proof (p. 23: I_P is the product of the Lemma 2.9 intertwiners); otherwise I_P = 0 makes the bound vacuous
--   - reading: "there exists a purification |ψ^(cmfWT)_{A,t}⟩_AP of ρ^(O(wt))_A" → one register P, initial state |p₀⟩ and oracle cmfWT such that for every algorithm the final state traces out to ρ^(O(wt))_A; reason: the proof builds cmfWT once (O^wt_∘ with purified permutation calls, p. 23) and the bound concerns the state that this oracle produces
--   - reading: (17) writes σ_label ∼ S_M → σ_label ∼ S^{(0)}_M (published prodSupport); reason: p. 14: "We will always sample σ_label ∼ S^{(0)}_M"
--   - reading: O(t^2/N^{1/8}) → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: labels l ∈ [0, M] in the query registers and the answer l' ⊕ F(l, α) → (2n+1)-bit strings (published oracleFn/QReg); strings encoding a number > M are answered by the identity; reason: the XOR needs a bit-string encoding; on labels in [0, M] the oracle is unchanged
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Theorem 3.7, p. 19

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Theorem 3.7** (Miloschewsky–Podder, arXiv:2609.20651v1, Theorem 3.7, p. 19). There exists a purification
`|ψ^{(cmfWT)}_{A,t}⟩_{AP}` of `ρ^{(O(wt))}_A` and an intertwiner `I_P : H(P) → H(P) ⊗ H(I)` such that
`‖(I_P · cmfWT − cpWT · I_P) |ψ^{(cmfWT)}_{A,t}⟩‖ = O(t²/N^{1/8})`.

**Formalization Note.** One construction — a finite purification register `P` initialized to `|p₀⟩`, an
oracle `cmfWT` on `X ⊗ Y ⊗ P`, and an isometry `I_P` with `I_P |p₀⟩ = |p₀⟩ |⊥⟩_I` — for every algorithm and
every `t ≥ 1`. Purification: for every algorithm `A` with `t` queries, tracing `P` out of
`|ψ^{(cmfWT)}_{A,t}⟩ = A_t cmfWT ⋯ cmfWT A_0 |0⟩_A |p₀⟩_P` gives `ρ^{(O(wt))}_A = E_σ ρ(|ψ^{(O(wt)_σ)}⟩)` of (17) with
`σ_label ∼ S^{(0)}_M`, `σ_edg ∼ S_edg` (the published `prodSupport`). `O(·)` is one absolute constant chosen
first. `n` even, any valid welded tree, `l = n/2`. -/
theorem theorem_3_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Even n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (p₀ : P)
        (cmfWT : Hil (QReg n × P) →L[ℂ] Hil (QReg n × P))
        (IP : Hil P →L[ℂ] Hil (P × Db (n / 2) G)),
        (∀ ψ, ‖IP ψ‖ = ‖ψ‖) ∧
        IP (WeldedPath.ket p₀) = WeldedPath.ket (p₀, emptyDb (n / 2) G) ∧
        ∀ (W : Type) [Fintype W] [DecidableEq W] (t : ℕ), 1 ≤ t →
        ∀ A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W t,
          traceOut (finalDb A cmfWT p₀) =
            avgMat (G.prodSupport (n / 2))
              (fun σ => densityOf (A.finalState (xorOracle (G.oracleFn (n / 2) σ)))) ∧
          ‖liftLast IP (liftOracle cmfWT (finalDb A cmfWT p₀)) -
              liftOracleSnd (cpWT (n / 2) G) (liftLast IP (finalDb A cmfWT p₀))‖ ≤
            C * (t : ℝ) ^ 2 / (2 ^ n : ℝ) ^ ((1 : ℝ) / 8) := by sorry

end WeldedTreeHard
