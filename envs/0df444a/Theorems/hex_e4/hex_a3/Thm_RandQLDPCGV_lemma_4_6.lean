-- Prove2me | Theorems.hex_e4.hex_a3.Thm_RandQLDPCGV_lemma_4_6
-- name    : RandQLDPCGV.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:57.618477+00:00
-- url     : https://prove2.me/theorems/e4a33f5a-bb60-58a5-9cc6-11c11d526ae5
-- title:
--   Lemma 4.6 — worst-case product distance of concatenated codes
-- statement:
--   Let $L_{\rm out}\le\mathbb F_p^{2mn}$ be a stabilizer code and $(L_i,\varphi_i)_{i\in[n]}$ arbitrary inner encodings. If $L_{\rm out}$ has ($q$-ary) distance at least $\delta_{\rm out}n$ and every $L_i$ has ($p$-ary) distance at least $\delta_{\rm inn}n_{\rm inn}$, with $\delta_{\rm out},\delta_{\rm inn}\ge0$, then
--   $$d(L_{\rm con})\ge\delta_{\rm out}\,\delta_{\rm inn}\,n\,n_{\rm inn}.$$
--
--   Unlike the GV-type bounds, this holds for every code of the ensemble and can be certified from the inner codes alone.
--
--   Differences from the source:
--   - generalization: L_out an [[n, k, d_out]]_q stabilizer code (dim L_out = m(n − k)) → any isotropic L_out ⩽ F_p^{2mn}; reason: the dimension of L_out is not used; every [[n, k]]_q code is isotropic, so the statement specializes to the printed one
--   - reading: δ_out, δ_inn (relative distances, sign unstated) → hypotheses 0 ≤ δ_out and 0 ≤ δ_inn; reason: relative distances are nonnegative; with both negative the product would be positive and the printed claim false
--   - encoding: W_i with L_i^⊥ = L_i ⊕ W_i and a symplectic isomorphism φ_i : F_p^{2m} → W_i → φ_i symplectic linear with image in L_i^⊥ meeting L_i only in 0 (IsInnerEncoding); reason: the image of such φ_i is exactly such a complement W_i, and every (W_i, φ_i) arises this way
--   - encoding: distance d (a minimum, undefined when L^⊥ = L) → d ∈ ℕ∞ with d = ∞ when L^⊥ = L; "distance at least x" as: every v ∈ L^⊥ \ L has weight ≥ x; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 4.6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Lemma 4.6 (arXiv:2610.02648v1, p. 20): if the outer code has (`q`-ary) distance at least
`δ_out n` and every inner code `L_i` has (`p`-ary) distance at least `δ_inn n_inn`, then the
concatenated code has distance at least `δ_out δ_inn n n_inn`, for every choice of the encodings. -/
theorem lemma_4_6 {p : ℕ} [Fact p.Prime] {n m ninn : ℕ}
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout)
    (L : Fin n → Submodule (ZMod p) (QV p (Fin ninn)))
    (φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)))
    (hφ : ∀ i, IsInnerEncoding (L i) (φ i))
    (δout δinn : ℝ) (hδout : 0 ≤ δout) (hδinn : 0 ≤ δinn)
    (hout : DistAtLeast wtBlk Lout (δout * n))
    (hinn : ∀ i, DistAtLeast wt (L i) (δinn * ninn)) :
    DistAtLeast wt (concat Lout L φ) (δout * δinn * (n * ninn)) := by sorry

end RandQLDPCGV
