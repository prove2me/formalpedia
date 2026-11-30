-- Prove2me | Theorems.hex_f8.hex_45.Thm_ConstGapCircuits_CG_triangle_hamiltonian
-- name    : ConstGapCircuits.CG.triangle_hamiltonian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:12.638199+00:00
-- url     : https://prove2.me/theorems/f8458496-d84b-56ed-a7ab-3b24ead51006
-- title:
--   Triangle counting for Pauli-indexed projectors
-- statement:
--   Let $n\ge1$ and, for each Pauli string $P$ on $n$ qubits, let $F_P$ be an orthogonal projector on $\mathbb C^d$. Assume $F_PF_Q=F_QF_P$ whenever $P$ and $Q$ commute, and that for every anticommuting pair $P,Q$, with $R$ the (phase-free) product $PQ$,
--
--   $$(F_P+F_Q+F_R)^2\succeq\lambda\,(F_P+F_Q+F_R).$$
--
--   Then $H=\sum_{P\in\mathcal P_n}F_P$ (sum over the $4^n-1$ non-identity strings) satisfies
--
--   $$H^2\succeq\bigl(1+4^{n-1}(\lambda-1)\bigr)H.$$
--
--   This is (3.6)--(3.9) of the source: commuting pairs contribute positive terms, anticommuting pairs are grouped into $\mathfrak{su}(2)$-triangles, every edge of the anticommutation graph lies in a unique triangle, and every Pauli string lies in $4^{n-1}$ triangles.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), proof of Lemma 3.4, eqs. (3.6)--(3.9)

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.triangle_hamiltonian (n : ℕ) (hn : 1 ≤ n) {d : ℕ}
    (F : (Fin n → Fin 4) → Matrix (Fin d) (Fin d) ℂ)
    (hF : ∀ p, F p * F p = F p ∧ (F p).IsHermitian)
    (hcomm : ∀ p q, ¬ CG.anti p q → F p * F q = F q * F p) (lam : ℝ)
    (hloc : ∀ p q, CG.anti p q →
      ((F p + F q + F (CG.pmul p q)) ^ 2 - (lam : ℂ) • (F p + F q + F (CG.pmul p q))).PosSemidef) :
    ((∑ p : PauliIndex n, F p.val) ^ 2 -
      ((1 + (4 : ℝ) ^ (n - 1) * (lam - 1) : ℝ) : ℂ) • ∑ p : PauliIndex n, F p.val).PosSemidef := by sorry

end ConstGapCircuits
