-- Prove2me | Theorems.hex_fc.hex_7d.Thm_WeldedTreeLB_lemma_2_3
-- name    : WeldedTreeLB.lemma_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:25.771008+00:00
-- url     : https://prove2.me/theorems/fc7db0fd-5caa-5860-8df3-7e478ae19870
-- title:
--   Lemma 2.3 — validity through sanitization: ‖|ψ_q⟩ − |ψ̄_q⟩‖ = O(q²/M^{1/2})
-- statement:
--   There is an absolute constant $C>0$ such that for every integer $M\ge3$, every encoding of $[M]$, every finite workspace and every algorithm making $q$ queries to a permutation of $[M]$ and its inverse: if $|\psi_q\rangle$ is the joint algorithm-database state after $q$ queries to $\mathrm{cpO}$ starting from the empty database, and $|\overline\psi_q\rangle$ is the vector obtained by replacing each query by $\overline{\mathrm{cpO}}$ (all other operations unchanged), then $\||\psi_q\rangle-|\overline\psi_q\rangle\|\le C\,q^2/M^{1/2}$.
--
--   Differences from the source:
--   - encoding: a quantum algorithm with arbitrary workspace and operations between queries → a unit initial state of the query registers and a finite workspace W, and unitaries U_0, …, U_q on all registers (oracle acting as O ⊗ I_W); reason: the standard purified query model; intermediate measurements are deferred
--   - generalization: elements of [M] have "fixed distinct bit-string encodings" (p. 5) → the statement holds for every injective encoding enc : [M] ↪ {0,1}^k; reason: a fixed encoding is one instance of the quantifier
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 2.3, p. 6

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm

namespace WeldedTreeLB

/-- **Lemma 2.3** (Validity through sanitization; arXiv:2609.26712v1, Lemma 2.3, p. 6, eq. (10)).
There is an absolute constant `C` such that for every `M ≥ 3`, every encoding of `[M]`, every finite
workspace, every algorithm making `q` queries to a permutation of `[M]` and its inverse, the joint
algorithm–database state `|ψ_q⟩` after `q` queries to `cpO` from the empty database and the vector
`|ψ̄_q⟩` obtained by replacing each query with `cpO̅` satisfy `‖|ψ_q⟩ − |ψ̄_q⟩‖ ≤ C q²/M^{1/2}`. -/
theorem lemma_2_3 : ∃ C : ℝ, 0 < C ∧
    ∀ (M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
      (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)), 3 ≤ M → IsAlg init U →
      ∀ q : ℕ, ‖cpState enc init U q - cpStateBar enc init U q‖ ≤
        C * (q : ℝ) ^ 2 / Real.sqrt M := by sorry

end WeldedTreeLB
