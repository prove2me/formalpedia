-- Prove2me | Theorems.hex_e2.hex_a6.Thm_WeldedTreeHard_lemma_4_5
-- name    : WeldedTreeHard.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:04.224537+00:00
-- url     : https://prove2.me/theorems/e2a6bc28-8622-5e3a-ae68-8fc24bd38877
-- title:
--   Lemma 4.5 — ‖Π ψ^(cpWT)‖² ≤ 2‖Π ψ^(c̃pWT)‖² + O(q³/√N) for every projector Π on the databases
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n\ge16$, welded tree with a proper coloring, algorithm $\mathcal A$ with $q\ge1$ queries and orthogonal projector $\Pi$ on the database register $I$: $\|\Pi|\psi^{(cpWT)}_{A,q}\rangle\|^2\le2\|\Pi|\psi^{(\widetilde{cpWT})}_{A,q}\rangle\|^2+C\,q^3/\sqrt N$.
--
--   Differences from the source:
--   - reading: O(q^3/√N) → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - encoding: "projector Π on I" → an idempotent self-adjoint operator on the database register, tensored with the identity; reason: all projectors are orthogonal (p. 5)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.5, p. 25

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.5** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.5, p. 25). For any quantum algorithm `A` and
projector `Π` on `I`, `‖Π |ψ^{(cpWT)}_{A,q}⟩‖² ≤ 2 ‖Π |ψ^{(c̃pWT)}_{A,q}⟩‖² + O(q³/√N)`.

**Formalization Note.** `O(·)` is one absolute constant chosen first; `Π` is any orthogonal projector on the
database register (idempotent and self-adjoint), with the identity on the algorithm registers; every
algorithm with `q ≥ 1` queries (the proof's `q ≤ √N/100` is not assumed); `n ≥ 16` even, `l = n/2`. -/
theorem lemma_4_5 :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ), 1 ≤ q →
      ∀ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (Proj : Hil (Db (n / 2) G) →L[ℂ] Hil (Db (n / 2) G)),
        IsIdempotentElem Proj → IsSelfAdjoint Proj →
        ‖liftLast Proj (psiCpWT (n / 2) G A)‖ ^ 2 ≤
          2 * ‖liftLast Proj (psiFresh (n / 2) G A)‖ ^ 2 + C * (q : ℝ) ^ 3 / Real.sqrt (2 ^ n) := by sorry

end WeldedTreeHard
