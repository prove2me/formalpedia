-- Prove2me | Theorems.hex_e3.hex_2a.Thm_RenyiNonaddAllP_lemma_III_4
-- name    : RenyiNonaddAllP.lemma_III_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:03.124437+00:00
-- url     : https://prove2.me/theorems/e32a247d-b8fe-56df-9f5c-b9cd5496e565
-- title:
--   Lemma III.4: $h_n(H)=\lambda_{\max}(P_{A,n}^{-1/2}T_n(H)P_{A,n}^{-1/2})=\inf\{\lambda:\lambda_{\max}(T_n(H-\lambda I_k))\le0\}$
-- statement:
--   Let $P$ be a projection on $\mathbb C^n\otimes\mathbb C^k$ with $P_A=\operatorname{Tr}_BP$ invertible, $T(H)=\operatorname{Tr}_B(P(I_n\otimes H))$ and $h$ the support function of the output set $\Phi_P(D_n)$. For every Hermitian $H\in M_k$,
--   $$h(H)=\lambda_{\max}\big(P_A^{-1/2}T(H)P_A^{-1/2}\big)=\inf\{\lambda\in\mathbb R:\lambda_{\max}(T(H-\lambda I_k))\le0\}.\qquad(30)$$
--
--   Differences from the source:
--   - generalization: n such that P_{A,n} is invertible, P_n a Haar-random projection → every orthogonal projection P on C^n ⊗ C^k with Tr_B P positive definite; reason: the lemma is a deterministic identity for each realization; every realization of P_n is such a projection, so the Lean statement specializes to the source
--   - encoding: P_{A,n} invertible → (ptrace2 P).PosDef; reason: P_A ≥ 0, so invertible ⇔ positive definite
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma III.4, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma III.4** (arXiv:2607.15210v2, p. 8). If `P_A = Tr_B P` is invertible, then for every
Hermitian `H`, `h_{Φ_P(D_n)}(H) = λ_max(P_A^{-1/2} T(H) P_A^{-1/2}) = inf{λ : λ_max(T(H − λI_k)) ≤ 0}`
(30), `T(H) = Tr_B(P(I_n ⊗ H))`. Stated for every projection `P` (every realization). -/
theorem lemma_III_4 (n k : ℕ) (P : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (hP : IsProj P)
    (hinv : (SuperaddPerm.ptrace2 P).PosDef) (H : Matrix (Fin k) (Fin k) ℂ) (hH : H.IsHermitian) :
    SuperaddPerm.supportFn (projChannel P '' {ρ | SuperaddPerm.IsDensity ρ}) H =
        lamMax (invSqrt (SuperaddPerm.ptrace2 P) * Tmap P H * invSqrt (SuperaddPerm.ptrace2 P)) ∧
      lamMax (invSqrt (SuperaddPerm.ptrace2 P) * Tmap P H * invSqrt (SuperaddPerm.ptrace2 P)) =
        sInf {l : ℝ | lamMax (Tmap P (H - ((l : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))) ≤ 0} := by sorry

end RenyiNonaddAllP
