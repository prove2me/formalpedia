-- Prove2me | Theorems.hex_ea.hex_21.Thm_ConstGapCircuits_CG_avg_projector_norm
-- name    : ConstGapCircuits.CG.avg_projector_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:46.953623+00:00
-- url     : https://prove2.me/theorems/ea21295b-10be-5aef-be3b-b190a19bb5de
-- title:
--   Essential norm of an average of projectors from a Hamiltonian gap
-- statement:
--   Let $P_1,\dots,P_L$ be orthogonal projectors on $\mathbb C^d$ and $Q$ the orthogonal projector whose fixed vectors are exactly the common fixed vectors of all $P_i$. Put $H=\sum_i(1-P_i)$. If $0\le\mu\le L$ and
--
--   $$H^2\succeq\mu H,$$
--
--   then
--
--   $$\Bigl\|\frac1L\sum_iP_i-Q\Bigr\|_{\mathrm{op}}\le 1-\frac{\mu}{L}.$$
--
--   This is the final step of the proofs of Theorem 2.7 and Lemma 3.4 of the source: "one minus the norm in the claim is the spectral gap of $H$ divided by $L$".
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), proofs of Theorem 2.7 and Lemma 3.4

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.avg_projector_norm {ι : Type} [Fintype ι] {d : ℕ}
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, P i * P i = P i ∧ (P i).IsHermitian) (hQ : Q * Q = Q ∧ Q.IsHermitian)
    (hfix : ∀ v : Fin d → ℂ, Matrix.mulVec Q v = v ↔ ∀ i, Matrix.mulVec (P i) v = v)
    (μ : ℝ) (hμ : 0 ≤ μ) (hμL : μ ≤ Fintype.card ι)
    (hH : ((∑ i, (1 - P i)) ^ 2 - (μ : ℂ) • ∑ i, (1 - P i)).PosSemidef) :
    opNorm ((Fintype.card ι : ℂ)⁻¹ • ∑ i, P i - Q) ≤ 1 - μ / Fintype.card ι := by sorry

end ConstGapCircuits
