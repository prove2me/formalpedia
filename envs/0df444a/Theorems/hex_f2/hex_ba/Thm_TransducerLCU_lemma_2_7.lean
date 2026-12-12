-- Prove2me | Theorems.hex_f2.hex_ba.Thm_TransducerLCU_lemma_2_7
-- name    : TransducerLCU.lemma_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:34.29963+00:00
-- url     : https://prove2.me/theorems/f2ba0dd2-f592-5546-b3d5-a71a299ce3b3
-- title:
--   Lemma 2.7 (basic properties of a transducer; corrected: $H_{\mathrm{priv}}\ne\{0\}$ in item 4) — $V$ unitary, $V=D+E(I-T)^{-1}B$, $\Gamma=(I-T)^{-1}B$, two identities, $w(S)\le2K(S)-1$
-- statement:
--   Let $S=\begin{pmatrix}D&E\\B&T\end{pmatrix}$ be a transducer of the linear map $V$ with catalyst map $\Gamma$ on finite-dimensional $H_{\mathrm{pub}}\oplus H_{\mathrm{priv}}$. Suppose $I-T$ is invertible, and let $K(S)=\|(I-T)^{-1}\|$. Then:
--   1. $V$ is unitary and $V=D+E(I-T)^{-1}B$;
--   2. $\Gamma=(I-T)^{-1}B$;
--   3. $E(I-T)^{-1}=V\Gamma^\dagger$ and $\Gamma\Gamma^\dagger=(I-T)^{-1}+(I-T^\dagger)^{-1}-I$;
--   4. if $H_{\mathrm{priv}}\ne\{0\}$, then $w(S)=\|\Gamma\|^2\le2K(S)-1$.
--
--   Differences from the source:
--   - correction: 4. w(S) ≤ 2K(S) − 1 (any finite-dimensional H_priv) → Nonempty κ → wComplexity Γ ≤ 2 * resolventNorm S − 1 (items 1–3 unchanged on the full domain); reason: for H_priv = {0} (allowed by Definition 2.5) every unitary S = V is a transducer with Γ = 0, I − T invertible and K(S) = 0, so item 4 reads 0 ≤ −1; the proof (18) maximizes over unit vectors of H_priv, which exist only when H_priv ≠ {0}. Excluded cases: item 4 for H_priv = {0} only
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Lemma 2.7, p. 12

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Lemma 2.7** (Basic properties of a transducer; arXiv:2609.40073v1, p. 12). Let `S = [D, E; B, T]`
be a transducer of the linear map `V` with catalyst map `Γ` on finite-dimensional `H_pub ⊕ H_priv`,
and suppose `I − T` is invertible; `K(S) = ‖(I − T)⁻¹‖`. Then
1. `V` is unitary and `V = D + E (I − T)⁻¹ B`;
2. `Γ = (I − T)⁻¹ B`;
3. `E (I − T)⁻¹ = V Γ†` and `Γ Γ† = (I − T)⁻¹ + (I − T†)⁻¹ − I`;
4. `w(S) = ‖Γ‖² ≤ 2 K(S) − 1` when `H_priv ≠ {0}` (corrected: for `H_priv = {0}` one has
   `w(S) = K(S) = 0` and the printed bound would read `0 ≤ −1`). -/
theorem lemma_2_7 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (hT : IsUnit (1 - tBlock S)) :
    (V ∈ Matrix.unitaryGroup ι ℂ ∧ V = dBlock S + eBlock S * (1 - tBlock S)⁻¹ * bBlock S) ∧
      Γ = (1 - tBlock S)⁻¹ * bBlock S ∧
      (eBlock S * (1 - tBlock S)⁻¹ = V * Γᴴ ∧
        Γ * Γᴴ = (1 - tBlock S)⁻¹ + (1 - (tBlock S)ᴴ)⁻¹ - 1) ∧
      (Nonempty κ → wComplexity Γ ≤ 2 * resolventNorm S - 1) := by sorry

end TransducerLCU
