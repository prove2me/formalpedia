-- Prove2me | Theorems.hex_fa.hex_8c.Thm_ConstructiveMOE_theorem_1_1
-- name    : ConstructiveMOE.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:15.701756+00:00
-- url     : https://prove2.me/theorems/fa8cd824-7c70-5896-a9a1-296dd26f7110
-- title:
--   Theorem 1.1 — the explicit channel $\Phi$ of (1.3) with $k=2^{32}$, $d=3\cdot2^{5268390106224805281791998}$ satisfies $2H_{\min}(\Phi)-H_{\min}(\Phi\otimes\Phi)>3/17179869184$
-- statement:
--   Let $k=2^{32}$ and $d=3\cdot2^{5268390106224805281791998}$. The explicit unitaries $U_1,\dots,U_k\in U(d)$ and the hermitian $F\in M_d(\mathbb C)$ written in Section 3 (with the Section 4.1 parameters $L=25/8$, $\eta=64k$, $m=350k(k-1)$, $M=(16k^2)^{4m}=2^{272m}$, $G=SL_2(\mathbb Z/M\mathbb Z)$, $d=|G|$) are such that the channel $\Phi:M_d(\mathbb C)\to M_k(\mathbb C)$,
--   $$[\Phi(\rho)]_{ij}=\frac1k\operatorname{Tr}(U_iF\rho FU_j^*)+\frac{\delta_{ij}}k\operatorname{Tr}((I_d-F^2)\rho),\qquad i,j=1,\dots,k,$$
--   satisfies
--   $$2H_{\min}(\Phi)-H_{\min}(\Phi\otimes\Phi)>\frac3{17179869184}.$$
--
--   Differences from the source:
--   - reading: "there are explicit unitaries $U_1,\dots,U_k\in U(d)$ and a hermitian $F$, all written in Section 3, such that …" → the statement about the specific $U_j$ (3.3) and $F$ (3.13) of Section 3 with the Section 4.1 parameters, as a conjunction: $|G|=3\cdot2^{5268390106224805281791998}$ (the theorem's $d$), every $U_j$ is unitary, $F$ is hermitian, and the gap inequality; reason: the theorem is about the written construction; an existential over unitaries would not be the explicit claim
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}(T_{A_q}/L)^{2m}$ (3.13) → the sum runs over the integer coordinate vectors $q$ (two $q$ with the same net point $A_q$ each contribute), as printed; reason: follows the display (3.13) literally; the trace bound (3.14) counts $(2\eta+1)^r$ terms, which matches a sum over $q$
--   - encoding: $H_{\min}$ and $H_{p,\min}$ as a minimum over density matrices → infimum (`⨅`) over all density matrices of the input space (entangled inputs included for the two-use channel); reason: the minimum is attained (compact domain, continuous entropy), and outputs of a channel are density matrices with entropy $\ge 0$, so the infimum is the minimum
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Theorem 1.1, p. 2

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_34.hex_27.Def_ConstructiveMOE_Params11

open Matrix

namespace ConstructiveMOE

/-- **Theorem 1.1**, Shou–Gorshkov, arXiv:2609.23946v2, p. 2. Let `k = 2^32` and
`d = 3 · 2^{5268390106224805281791998}`. The explicit unitaries `U_1, …, U_k ∈ U(d)` and the
hermitian `F ∈ M_d(C)` of Section 3 (with the Section 4.1 parameters `L = 25/8`, `η = 64k`,
`m = 350k(k − 1)`, `M = (16k²)^{4m} = 2^{272m}`, `G = SL₂(Z/MZ)`, `d = |G|`) are such that the
channel `Φ : M_d(C) → M_k(C)`,
`[Φ(ρ)]_ij = (1/k) Tr(U_i F ρ F U_j*) + (δ_ij/k) Tr((I_d − F²)ρ)` (1.3), satisfies
`2 H_min(Φ) − H_min(Φ ⊗ Φ) > 3/17179869184` (1.4). -/
theorem theorem_1_1 :
    Fintype.card G11 = 3 * 2 ^ 5268390106224805281791998 ∧
    (∀ j, U11 j ∈ Matrix.unitaryGroup G11 ℂ) ∧ F11.IsHermitian ∧
    2 * Hmin Phi11 - Hmin (tensorMap Phi11 Phi11) > 3 / 17179869184 := by sorry

end ConstructiveMOE
