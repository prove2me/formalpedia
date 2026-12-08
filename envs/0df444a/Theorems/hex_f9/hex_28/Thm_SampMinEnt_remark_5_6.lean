-- Prove2me | Theorems.hex_f9.hex_28.Thm_SampMinEnt_remark_5_6
-- name    : SampMinEnt.remark_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:50.8244+00:00
-- url     : https://prove2.me/theorems/f928785d-6cd5-5e25-b83b-005905fbf378
-- title:
--   Remark 5.6, p. 24 — split states preserve classicality on $A$, $B$ and $D_1$
-- statement:
--   Let $D=D_1D_2$, $\sigma_C\ge0$ with $\operatorname{supp}\rho_C\subseteq\operatorname{supp}\sigma_C$. If $\rho_{ABCD_1}=\operatorname{tr}_{D_2}|\Psi\rangle\langle\Psi|$ is classical on $A$, $B$ and $D_1$ (all its entries with different $A$, $B$ or $D_1$ labels vanish), then so is $\rho^\alpha_{ABCD_1}$ for every split state $|\Psi^\alpha\rangle=Q^\alpha_{AD}|\Psi\rangle$ and every $\alpha\in[m]$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: classical relative to some orthonormal bases of A, B, D_1 → classical relative to the standard bases of the index types; reason: any orthonormal bases become the standard ones after relabeling the systems; the construction is basis-covariant
--   - generalization: the split states of Lemma 5.4 → the split states for any thresholds h (no monotonicity or endpoint conditions); reason: the proof uses only that P^α is a spectral projector of ρ_BC/σ_C; Lemma 5.4's thresholds are a special case
--   - generalization: a pure state → any vector; reason: as in Lemma 5.4
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Remark 5.6, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Remark 5.6 (Preservation of classicality properties), p. 24:
"Suppose that D = D_1D_2 is bipartite, and that ρ_{ABCD_1} is classical on A, B, and D_1 (relative
to some orthonormal bases of these subsystems). Then ρ^α_{ABCD_1} is classical on A, B, and D_1
(relative to the same bases), for any α ∈ [m]."
The bases are the standard bases of the index types (any orthonormal bases are standard after a
relabeling of `A`, `B`, `D_1`). The split states are those of Lemma 5.4 for any thresholds `h`.
-/

namespace SampMinEnt

/-- Remark 5.6: classicality of `ρ_{ABCD_1}` on `A`, `B`, `D_1` (vanishing of every entry whose
`A`, `B` or `D_1` labels differ) passes to every split state, for any thresholds. -/
theorem remark_5_6 {a b c d₁ d₂ : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (Ψ : (a × (b × c)) × (d₁ × d₂) → ℂ) (σ : Matrix c c ℂ) (hσ : σ.PosSemidef)
    (hsupp : SuppLE (ptraceLeft (ptraceLeft (stateABC Ψ))) σ) (m : ℕ) (h : ℕ → ℝ) :
    let ρD₁ : ((a × (b × c)) × (d₁ × d₂) → ℂ) →
        Matrix ((a × (b × c)) × d₁) ((a × (b × c)) × d₁) ℂ :=
      fun φ => ptraceRight ((proj φ).submatrix (Equiv.prodAssoc _ d₁ d₂) (Equiv.prodAssoc _ d₁ d₂))
    let classicalABD₁ : Matrix ((a × (b × c)) × d₁) ((a × (b × c)) × d₁) ℂ → Prop :=
      fun M => ∀ v w, (v.1.1 ≠ w.1.1 ∨ v.1.2.1 ≠ w.1.2.1 ∨ v.2 ≠ w.2) → M v w = 0
    classicalABD₁ (ρD₁ Ψ) → ∀ i : Fin m, classicalABD₁ (ρD₁ (splitVec Ψ σ m h i)) := by sorry

end SampMinEnt
