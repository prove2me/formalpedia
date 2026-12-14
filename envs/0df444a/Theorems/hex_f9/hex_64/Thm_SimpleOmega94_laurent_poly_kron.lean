-- Prove2me | Theorems.hex_f9.hex_64.Thm_SimpleOmega94_laurent_poly_kron
-- name    : SimpleOmega94.laurent_poly_kron
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T13:33:11.024074+00:00
-- url     : https://prove2.me/theorems/f964ba1d-ef56-54f0-b6fa-ad38e73acf32
-- title:
--   Laurent polynomial limit convergence and Kronecker additivity (Lemma 4.2(1) helper)
-- statement:
--   Let $E$ be a field, $d \ge 2$, and let $H$ be a positive-scale price of scale $D > 0$ on $d$ sites over $E$ (with $\varphi_E = e^{H/D}$). For any $b > 0$ and any nonzero coordinate tensor $A$ over $E[x]$ (polynomial entries in one indeterminate $x$), define the weighted coefficient sum $N_b(A) := \sum_i e^{-bi/D} \varphi_E([x^i] A)$.
--
--   Prove that the polynomial Laurent limit
--   \[
--     p_b(A) \;:=\; \lim_{n \to \infty} \frac{D}{n} \ln N_b\bigl(A^{\otimes n}\bigr) \;=\; \lim_{n \to \infty} \frac{1}{n} \max_i \bigl(H([x^i] A^{\otimes n}) - b i\bigr)
--   \]
--   exists for all $b > 0$ and all nonzero $E[x]$-tensors $A$, is monotone under $E[x]$-matrix restrictions, and is strictly additive under Kronecker products:
--   \[
--     p_b(T \otimes U) \;=\; p_b(T) + p_b(U).
--   \]
--
--   This supplies the key $\otimes$-additivity engine for the Laurent lift in Lemma 4.2(1).

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94

/-- **Laurent polynomial norm multiplicativity and monotonicity (helper for Lemma 4.2(1)):**
For any field `E`, `d ≥ 2`, and positive-scale price `H_E : ScalePrice E d hd` of scale `D`,
the weighted `L^1` polynomial norm
`normP b n c := ∑ i ∈ Finset.range (degBound c + 1), exp (-b * i / D) * H_E.point (toQ (coeff_i c))`
has an asymptotic regularized limit `pPoly b n c = lim_{m → ∞} (D * log (normP b (c^{⊗ m}))) / m`
that is:
1. convergent from `normP` on every nonzero polynomial coordinate tensor `c`,
2. Kronecker-additive (`pPoly b (c₁ ⊗ c₂) = pPoly b c₁ + pPoly b c₂`) for all `b > 0`, and
3. monotone under `Polynomial E`-matrix restrictions for all `b ≥ 0`. -/
theorem laurent_poly_kron :
    ∀ (E : Type) [Field E] {d : ℕ} (hd : 1 < d) (H_E : ScalePrice E d hd),
      let D : ℝ := H_E.scale
      let kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
          (∀ s, Fin (n₁ s * n₂ s)) → A :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let phiE {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → E) : ℝ :=
        H_E.point (MME.TensorQ.toQ (coordTensor E n c))
      let degBound {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → Polynomial E) : ℕ :=
        Finset.univ.sup fun idx => (c idx).natDegree
      let normP (b : ℝ) {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → Polynomial E) : ℝ :=
        ∑ i ∈ Finset.range (degBound c + 1),
          Real.exp (-b * (i : ℝ) / D) * phiE (fun idx => (c idx).coeff i)
      ∃ pPoly : ℝ → ∀ (n : Fin d → ℕ), ((∀ s, Fin (n s)) → Polynomial E) → ℝ,
        (∀ (b : ℝ) (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → Polynomial E),
          (∃ idx, c idx ≠ 0) →
          Tendsto
            (fun m : ℕ =>
              (D * Real.log (normP b (kronPowCoord c m))) / (m : ℝ))
            atTop (𝓝 (pPoly b n c))) ∧
        (∀ (b : ℝ), 0 < b →
          ∀ (n₁ n₂ : Fin d → ℕ)
            (c₁ : (∀ s, Fin (n₁ s)) → Polynomial E)
            (c₂ : (∀ s, Fin (n₂ s)) → Polynomial E),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          pPoly b (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) =
            pPoly b n₁ c₁ + pPoly b n₂ c₂) ∧
        (∀ (b : ℝ), 0 < b →
          ∀ (n₁ n₂ : Fin d → ℕ)
            (c₁ : (∀ s, Fin (n₁ s)) → Polynomial E)
            (c₂ : (∀ s, Fin (n₂ s)) → Polynomial E),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → Polynomial E,
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          pPoly b n₁ c₁ ≤ pPoly b n₂ c₂) := by
  sorry

end SimpleOmega94
