-- Prove2me | Theorems.hex_e1.hex_bd.Thm_ChoiAlmostIID_theorem_1
-- name    : ChoiAlmostIID.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:59.177647+00:00
-- url     : https://prove2.me/theorems/e1bdbd60-3ac4-5575-9065-bcd256a075ed
-- title:
--   Theorem 1 (universal robustness of classical communication), Eq. (91) — $C_{\mathrm{univ}}(\mathfrak S_\Phi)=\inf_{\mathbf N\in\mathfrak S_\Phi}C(\mathbf N)=C(\Phi)$
-- statement:
--   Let $\Phi\in\mathrm{CPTP}(A,B)$ be a channel between finite-dimensional systems. Then
--   $$C_{\mathrm{univ}}(\mathfrak S_\Phi)=\inf_{\mathbf N\in\mathfrak S_\Phi}C(\mathbf N)=C(\Phi).$$
--   $\mathfrak S_\Phi$ is the class of channel sequences that are $(n\ r_n)$-Choi-almost-iid along $\Phi$ for one sequence $r_n\le n$ with $r_n/n\to0$. An $(n,M_n)$ classical code is a message set of size $M_n$, encoding states $\rho_m\in\mathcal D(A^n)$ and a decoding POVM $\{D_m\}$ on $B^n$, with maximal error $\varepsilon_{\max}=\max_m(1-\mathrm{Tr}[D_m\mathcal N^{(n)}(\rho_m)])$; $R\ge0$ is achievable for $\mathbf N$ if some codes have $\varepsilon_{\max}\to0$ and $\liminf\frac1n\log_2M_n\ge R$, and $C(\mathbf N)$ is the supremum of achievable rates (Definition 3); $C(\Phi)$ is $C$ of the memoryless sequence $\{\Phi^{\otimes n}\}$. $R$ is universally achievable if ONE code sequence with $\liminf\frac1n\log_2M_n\ge R$ has $\varepsilon_{\max}\to0$ for every $\mathbf N\in\mathfrak S_\Phi$, and $C_{\mathrm{univ}}(\mathfrak S_\Phi)$ is the supremum of these rates (Definition 4). Two conjuncts: $C_{\mathrm{univ}}=\inf C$ and $\inf C=C(\Phi)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: capacities as suprema of achievable rates (real numbers) → suprema in [0, infinity] (ENNReal.ofReal of the achievable rates R >= 0); reason: the paper never proves the set of achievable rates bounded; a real sSup would return the junk value 0 on an unbounded set
--   - encoding: liminf_n (1/n) log M_n >= R → for every delta > 0, eventually (1/n) log_2 M_n >= R - delta; reason: equivalent for every real sequence (liminf in the extended reals); avoids the junk liminf of an unbounded real sequence
--   - encoding: message set / message system of size M_n, |M_n| → a finite nonempty type (M_n >= 1); reason: a code has at least one message; excludes only the empty code, for which log 0 is undefined
--   - encoding: for every n, N^(n) is (n r_n)-Choi-almost-iid along Phi (class S_Phi, p. 16) → for every n >= 1, and every N^(n) (including n = 0) a channel; reason: Definition 2 is stated for n >= 1; a single blocklength does not affect any limit
-- source:
--   arXiv:2610.00442v1, Theorem 1, p. 19

import Mathlib
import Definitions.hex_24.hex_ec.Def_ChoiAlmostIID_Capacity

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Theorem 1, Eq. (91), p. 19 (universal robustness of classical communication): for every
`Φ ∈ CPTP(A, B)`, `C_univ(𝔖_Φ) = inf_{N ∈ 𝔖_Φ} C(N) = C(Φ)`, where `C(Φ) = C({Φ^{⊗n}})` is the
operational classical capacity of the memoryless sequence (Definition 3). -/
theorem theorem_1 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) :
    capCUniv Φ = ⨅ N ∈ choiClass Φ, capC N ∧
    ⨅ N ∈ choiClass Φ, capC N = capC (memoryless Φ) := by sorry

end ChoiAlmostIID
