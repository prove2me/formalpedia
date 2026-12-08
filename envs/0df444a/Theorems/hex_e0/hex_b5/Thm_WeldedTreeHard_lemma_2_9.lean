-- Prove2me | Theorems.hex_e0.hex_b5.Thm_WeldedTreeHard_lemma_2_9
-- name    : WeldedTreeHard.lemma_2_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:36.627725+00:00
-- url     : https://prove2.me/theorems/e0b578ca-63f8-555b-a648-5c8b052f6c65
-- title:
--   Lemma 2.9 — general-input intertwiner: ‖(I_S cmfO_S − cpO_S I_S)|ψ_q⟩‖ ≤ K(q+1)²/|S|^{1/4} for every finite nonempty S
-- statement:
--   There is an absolute constant $K>0$ such that for every finite nonempty set $S$ there are a purified realization $cmfO_S$ of the uniformly random permutation oracle $O_S$ with private register $P_S$ initialized to $|\perp\rangle_{P_S}$, and an isometry $I_S:H(P_S)\to H(P_S)\otimes H(\mathcal I_S)$ with $I_S|\perp\rangle_{P_S}=|\perp\rangle_{P_S}|\perp\rangle_{\mathcal I_S}$, such that for every state $|\psi_q\rangle$ obtained from $|0\rangle_A|\perp\rangle_{P_S}$ by an algorithm with $q$ calls to $cmfO_S$, $\|(I_S\,cmfO_S-cpO_S\,I_S)|\psi_q\rangle\|\le K(q+1)^2/|S|^{1/4}$.
--
--   Differences from the source:
--   - reading: "a purified realization cmfO_S of O_S" → for every algorithm (finite workspace, forward/inverse queries), Tr_{P_S} of its final state with cmfO_S equals E_{ϕ∼Sym(S)} of its pure final state with O_ϕ; reason: property (113) of Lemma A.1, which the proof (pp. 54-55) inherits
--   - generalization: O_S answering with the permutation value → one construction (P_S, |⊥⟩, I_S, cmfO_S) serving every answer map g : S → {0,1}^l; reason: any encoding of S by bit strings is one such g; Lemma A.1 provides the operators for every g
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 2.9 (General-input Intertwiner), p. 11

import Mathlib
import Definitions.hex_f0.hex_86.Def_WeldedTreeHard_PermOracle

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 2.9** (General-input Intertwiner; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 2.9, pp. 11–12).
For a finite nonempty set `S`, let `O_S` denote oracle access to a uniformly random permutation of `S`
which is sampled at the start. Let `I_S` store partial injective maps from `S` to `S`, and let `cpO_S` be the
corresponding compressed permutation oracle. There exist a purified realization `cmfO_S` of `O_S`, with
private register `P_S` initialized to `|⊥⟩_{P_S}`, and an isometry `I_S : H(P_S) → H(P_S) ⊗ H(I_S)` such that,
for an absolute constant `K` and any state `|ψ_q⟩` obtained from `|0⟩_A |⊥⟩_{P_S}` using `q` calls to `cmfO_S`,
`‖(I_S cmfO_S − cpO_S I_S) |ψ_q⟩‖ ≤ K (q + 1)²/|S|^{1/4}`. Additionally, `I_S |⊥⟩_{P_S} = |⊥⟩_{P_S} |⊥⟩_{I_S}`.

**Formalization Note.** `K > 0` is chosen before `S`, the algorithm and `q`. "Purified realization": for
every algorithm (finite workspace, forward and inverse queries), tracing out `P_S` from its final state
with `cmfO_S` equals `E_{ϕ ∼ Sym(S)}` of its pure final state with `O_ϕ` (`IsPurifiedRealization`, the
property (113) the proof inherits from Lemma A.1). The oracles answer with a map `g : S → {0,1}^l`, and
one construction `(P_S, |⊥⟩_{P_S}, I_S, cmfO_S)` serves every `l` and `g`. `|ψ_q⟩` is the final state of any
algorithm with `q` calls (`q ≥ 0`). -/
theorem lemma_2_9 :
    ∃ K : ℝ, 0 < K ∧
      ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S],
      ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (p₀ : P)
        (cmf : (l : ℕ) → (S → Qubits l) →
          (Hil (((Bool × S) × Qubits l) × P) →L[ℂ] Hil (((Bool × S) × Qubits l) × P)))
        (IS : Hil P →L[ℂ] Hil (P × InjS S)),
        (∀ l : ℕ, IsPurifiedRealization l (cmf l) p₀) ∧
        (∀ ψ, ‖IS ψ‖ = ‖ψ‖) ∧
        IS (WeldedPath.ket p₀) = WeldedPath.ket (p₀, (⊥ : InjS S)) ∧
        ∀ (l : ℕ) (g : S → Qubits l) (W : Type) [Fintype W] [DecidableEq W] (q : ℕ)
          (A : QueryAlg (Bool × S) (Qubits l) W q),
          ‖liftLast IS (liftOracle (cmf l g) (finalDb A (cmf l g) p₀)) -
              liftOracleSnd (cpOS g) (liftLast IS (finalDb A (cmf l g) p₀))‖ ≤
            K * ((q : ℝ) + 1) ^ 2 / (Fintype.card S : ℝ) ^ ((1 : ℝ) / 4) := by sorry

end WeldedTreeHard
