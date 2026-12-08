-- Prove2me | Theorems.hex_f5.hex_cd.Thm_SampMinEnt_lemma_5_4
-- name    : SampMinEnt.lemma_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:58.004596+00:00
-- url     : https://prove2.me/theorems/f5cdde97-cec4-50f5-a3f3-1272929defbc
-- title:
--   Lemma 5.4, p. 21 — entropy splitting: orthogonal $Q^\alpha_{AD}$, $P^\alpha_{BC}$ with (31)-(35)
-- statement:
--   Let $|\Psi_{ABCD}\rangle$ be a vector, $\sigma_C\ge0$ with $\operatorname{supp}\rho_C\subseteq\operatorname{supp}\sigma_C$, $m\ge1$ and $h_0\le h_1\le\dots\le h_m$ reals with $h_0=H(B|C)_{\rho/\sigma}$ and $h_m=H(AB|C)_{\rho/\sigma}-H(A|BC)_\rho$. For the projectors $Q^\alpha_{AD}$, $P^\alpha_{BC}$ of the proof (spectral projectors onto $]\mu_\alpha,\mu_{\alpha-1}]$, $\mu_\alpha=2^{-h_\alpha}$) and $|\Psi^\alpha\rangle=Q^\alpha_{AD}|\Psi\rangle$ (33). First, $h_0\le h_m$ for $\Psi\neq0$, i.e. $H(B|C)_{\rho/\sigma}\le H(AB|C)_{\rho/\sigma}-H(A|BC)_\rho$, so such a tuple exists (p. 22). Then: the $Q^\alpha$ are mutually orthogonal projectors, the $P^\alpha$ are mutually orthogonal projectors, $|\Psi^\alpha\rangle=\sigma_C^{1/2}P^\alpha_{BC}\sigma_C^{-1/2}|\Psi\rangle$ (34), $\sum_\alpha|\Psi^\alpha\rangle=|\Psi\rangle$ (35), and for every $\alpha\in[m]$
--   $$H(A|BC)_{\rho^\alpha}\ge H(AB|C)_{\rho/\sigma}-h_\alpha\ \ (31),\qquad H(B|C)_{\rho^\alpha/\sigma}\ge h_{\alpha-1}\ \ (32).$$
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - generalization: there are mutually orthogonal projectors {Q^α_AD} (and {P^α_BC}) with (31)-(35) → the explicit projectors of the proof have all these properties; reason: the explicit construction is what Remark 5.7, Lemma 5.8 and Definition 6.1 use; it implies the existence statement
--   - reading: P^α, Q^α = Σ over the Schmidt vectors of (36) with λ ∈ ]µ_α, µ_{α−1}] → spectral projectors onto ]µ_α, µ_{α−1}] ∩ ]0, ∞[; reason: a Schmidt decomposition has positive coefficients only; Remark 5.7 holds only under this reading (see the Splitting definition)
--   - generalization: |Ψ_ABCD⟩ a pure state → any vector; reason: Definition 6.1 applies the lemma to subnormalised split states; unit vectors are a special case
--   - encoding: m ∈ ℕ → 1 ≤ m; reason: [m] = ∅ for m = 0, where the lemma has no content and h_0 = h_m is not implied
--   - encoding: h_0 ≤ h_m for the pure state |Ψ⟩ (p. 22) → stated under Ψ ≠ 0; reason: a pure state is nonzero; for Ψ = 0 both entropies are +∞ and the difference +∞ − (+∞) is undefined
--   - encoding: a monotone (m+1)-tuple with the two endpoint values → h : ℕ → ℝ monotone on 0..m with the endpoint equations as EReal equalities; reason: the endpoint equations force the entropies to be finite, as in the paper
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 5.4, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 5.4 (Entropy splitting), pp. 21-22: "Let ρ_ABCD =
|Ψ_ABCD⟩⟨Ψ_ABCD| be a pure state and let σ_C be a nonnegative operator. Let h_0 ≤ h_1 ≤ ⋯ ≤ h_m be an
(m+1)-tuple of monotonically increasing real values with minimum and maximum given by
h_0 := H(B|C)_{ρ/σ}, h_m := H(AB|C)_{ρ/σ} − H(A|BC)_ρ. Then there are mutually orthogonal projectors
{Q^α_AD}_{α∈[m]} with the property that H(A|BC)_{ρ^α} ≥ H(AB|C)_{ρ/σ} − h_α (31)
H(B|C)_{ρ^α/σ} ≥ h_{α−1} (32) where ρ^α_ABCD = |Ψ^α_ABCD⟩⟨Ψ^α_ABCD| is defined as
|Ψ^α_ABCD⟩ := Q^α_AD|Ψ_ABCD⟩. (33) An alternative expression for these states is
|Ψ^α_ABCD⟩ := σ_C^{1/2} P^α_BC σ_C^{−1/2}|Ψ_ABCD⟩, (34) where {P^α_BC}_{α∈[m]} are mutually orthogonal
projectors. They satisfy Σ_{α∈[m]} |Ψ^α⟩ = |Ψ⟩ (35)." p. 22: "Note that, according to the chain rule
(Lemma 5.2 (iv)), h_0 ≤ h_m, i.e., there always exists a tuple of reals as defined in the lemma."
The projectors are the explicit ones of the proof (`splitQ`, `splitP`); `α = i + 1` for
`i : Fin m`, so `h_α = h (i+1)` and `h_{α−1} = h i`. Standing assumption: supp ρ_C ⊆ supp σ_C.
-/

namespace SampMinEnt

/-- Lemma 5.4 for the explicit spectral projectors of its proof, for any vector `|Ψ_ABCD⟩` and
`m ≥ 1`. -/
theorem lemma_5_4 {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] (Ψ : (a × (b × c)) × d → ℂ)
    (σ : Matrix c c ℂ) (hσ : σ.PosSemidef) (hsupp : SuppLE (ptraceLeft (ptraceLeft (stateABC Ψ))) σ)
    (m : ℕ) (hm : 1 ≤ m) :
    -- `h_0 ≤ h_m` (by Lemma 5.2 (iv)), so a tuple as in the lemma exists (p. 22)
    (Ψ ≠ 0 → entB_C Ψ σ ≤ entAB_C Ψ σ - entA_BC Ψ) ∧
    ∀ (h : ℕ → ℝ), (∀ k, k < m → h k ≤ h (k + 1)) →
    ((h 0 : ℝ) : EReal) = entB_C Ψ σ → ((h m : ℝ) : EReal) = entAB_C Ψ σ - entA_BC Ψ →
    -- the `Q^α_AD` are mutually orthogonal projectors
    (∀ i, IsProj (splitQ Ψ σ m h i)) ∧
    (∀ i j, i ≠ j → splitQ Ψ σ m h i * splitQ Ψ σ m h j = 0) ∧
    -- the `P^α_BC` are mutually orthogonal projectors
    (∀ i, IsProj (splitP Ψ σ m h i)) ∧
    (∀ i j, i ≠ j → splitP Ψ σ m h i * splitP Ψ σ m h j = 0) ∧
    -- (33) = (34)
    (∀ i, splitVec Ψ σ m h i = (opC (a := a) (b := b) (d := d) (sqrtOp σ)) *ᵥ
        ((opBC (a := a) (d := d) (splitP Ψ σ m h i)) *ᵥ
          ((opC (a := a) (b := b) (d := d) (invSqrt σ)) *ᵥ Ψ))) ∧
    -- (35)
    (∑ i, splitVec Ψ σ m h i = Ψ) ∧
    -- (31)
    (∀ i : Fin m, entAB_C Ψ σ - ((h (i.val + 1) : ℝ) : EReal) ≤ entA_BC (splitVec Ψ σ m h i)) ∧
    -- (32)
    (∀ i : Fin m, ((h i.val : ℝ) : EReal) ≤ entB_C (splitVec Ψ σ m h i) σ) := by sorry

end SampMinEnt
