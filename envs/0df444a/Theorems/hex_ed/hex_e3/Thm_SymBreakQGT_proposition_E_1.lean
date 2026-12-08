-- Prove2me | Theorems.hex_ed.hex_e3.Thm_SymBreakQGT_proposition_E_1
-- name    : SymBreakQGT.proposition_E_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:03:39.365568+00:00
-- url     : https://prove2.me/theorems/ede39f96-7fe6-5d37-b443-e02aacc94fb9
-- title:
--   Proposition E.1 — no fixed finite q-sampling determines the rate: R(ρ→ρ′) = s_{q₀} < min_{q∈S} s_q, q₀ ∉ S the unique minimizer
-- statement:
--   **Proposition E.1** (no fixed finite q-sampling universally determines the conversion rate; formal
--   statement of Proposition 2; arXiv:2609.11926v3, SM p. 26). With
--   `s_q = sup{r ≥ 0 : Q^q_ρ ≥ r Q^q_ρ'}` (E.22): for every nonempty finite `S ⊆ [1/2, 1]` (fixed
--   independently of the states) there are full-rank states `ρ`, `ρ'` with
--   `Sym_{U(1)}(ρ) = Sym_{U(1)}(ρ') = {e}` and `q₀ ∈ (1/2, 1) \ S` with `R(ρ → ρ') = s_{q₀} < min_{q∈S} s_q`
--   (E.23); moreover `q₀` is the unique minimizer of `s_q` on `[1/2, 1]`. The states live on the systems
--   of the proof: input qubit ⊗ classical flag (`H = |1⟩⟨1| ⊗ I`), output qubit (`H = |1⟩⟨1|`), with
--   `U(e^{iθ}) = e^{−iHθ}` (E.1), (E.7)-(E.8).
--
--   Differences from the source:
--   - encoding: G = U(1) with U(e^{iθ}) = e^{−iHθ} → Mathlib's Circle; the QGT is taken along the tangent vector of θ ↦ e^{iθ} at 0 (thetaTangent); reason: the coordinate θ of (E.1)
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - reading: "there exist full-rank states ρ, ρ′" (systems and U(1) representations unspecified) → states on the qubit ⊗ flag (H = |1⟩⟨1| ⊗ I) and qubit (H = |1⟩⟨1|) systems of the proof, U(e^{iθ}) = e^{−iHθ}; reason: the construction (E.1), (E.7)-(E.8); existence on these systems gives the stated existence
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Proposition E.1, SM p. 26 (PDF 36)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_49.hex_48.Def_SymBreakQGT_Examples

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition E.1** (no fixed finite q-sampling universally determines the conversion rate; formal
statement of Proposition 2; arXiv:2609.11926v3, SM p. 26). With
`s_q = sup{r ≥ 0 : Q^q_ρ ≥ r Q^q_ρ'}` (E.22): for every nonempty finite `S ⊆ [1/2, 1]` (fixed
independently of the states) there are full-rank states `ρ`, `ρ'` with
`Sym_{U(1)}(ρ) = Sym_{U(1)}(ρ') = {e}` and `q₀ ∈ (1/2, 1) \ S` with `R(ρ → ρ') = s_{q₀} < min_{q∈S} s_q`
(E.23); moreover `q₀` is the unique minimizer of `s_q` on `[1/2, 1]`. The states live on the systems
of the proof: input qubit ⊗ classical flag (`H = |1⟩⟨1| ⊗ I`), output qubit (`H = |1⟩⟨1|`), with
`U(e^{iθ}) = e^{−iHθ}` (E.1), (E.7)-(E.8). -/
theorem proposition_E_1 (S : Finset ℝ) (hS : S.Nonempty) (hS' : ∀ q ∈ S, q ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ρ' : Matrix (Fin 2) (Fin 2) ℂ) (q₀ : ℝ),
      let s : ℝ → ℝ≥0∞ := fun q => supRatio (scalarQGTMat qubitFlagRep ρ q) (scalarQGTMat qubitRep ρ' q)
      IsState ρ ∧ IsState ρ' ∧ ρ.PosDef ∧ ρ'.PosDef ∧
      Sym qubitFlagRep ρ = {1} ∧ Sym qubitRep ρ' = {1} ∧
      q₀ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ q₀ ∉ S ∧
      convRate qubitFlagRep qubitRep ρ ρ' = s q₀ ∧ s q₀ < S.inf' hS s ∧
      (∀ q ∈ Set.Icc (1 / 2 : ℝ) 1, s q₀ ≤ s q) ∧
      (∀ q ∈ Set.Icc (1 / 2 : ℝ) 1, s q = s q₀ → q = q₀) := by sorry

end SymBreakQGT
