-- Prove2me | Theorems.hex_f8.hex_c4.Thm_HaagEntropic_eq_33
-- name    : HaagEntropic.eq_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:18.615483+00:00
-- url     : https://prove2.me/theorems/f8c41ed8-141c-595a-91eb-a0b0318c6bfa
-- title:
--   Eq. (33) — $I(D_m:C_n\mid A_{m,n})_\Omega=I(D_m:C_n\mid B_{m,n})_\Omega$
-- statement:
--   In the setting of Section 4, for a unit vector $\Omega$ (pure global state) and $m\le n$, purity and (31) imply that the conditional mutual information is invariant under exchanging $A\leftrightarrow B$:
--   $$I(D_m:C_n\mid A_{m,n})_\Omega=I(D_m:C_n\mid B_{m,n})_\Omega,$$
--   where $I(D_m:C_n\mid A_{m,n})_\Omega=S(D_m\vee A_{m,n})+S(C_n\vee A_{m,n})-S(A_{m,n})-S(D_m\vee C_n\vee A_{m,n})$ is the usual form (32) and the right-hand side is the same expression with $A_{m,n}$ replaced by $B_{m,n}$.
--
--   Differences from the source:
--   - reading: I(D_m : C_n | A_{m,n})_Ω in (33), defined for pure states by (4) and equal to (32) by footnote 2 → the usual form (32) on both sides, with entropies in [0, ∞] combined in EReal; reason: with formula (4) exchanging A ↔ B gives literally the same four terms, so (33) would be a tautology; the paper derives (33) from purity and (31), which is the content of the identity for the usual form (32)
--   - reading: finite-dimensional matrix algebras A_n, B_n (p. 10; 'finite matrix algebras', p. 2) → unital *-subalgebras of B(H) spanned by a system of k × k matrix units e_ij (k ≥ 1, linearly independent) with Σ_i e_ii = 1 (full matrix algebras M_k(ℂ), k ≥ 1; this forces H ≠ 0); reason: the paper treats A_n, D_n, A_{m,n} as finite type I factors (pp. 3, 10) and uses that A_m is a factor in (30), (38); unital because A_n ⊂ A is approximating B(H) with A ∨ B = B(H)
--   - encoding: commuting von Neumann algebras A = ⋁_n A_n, B = ⋁_n B_n with A ∨ B = B(H) → every A_m commutes with every B_n, A := (⋃_n A_n)″, B := (⋃_n B_n)″, and the commutant of ⋃A_n ∪ ⋃B_n is ℂ1; reason: A and B commute iff their generators do; A ∨ B = B(H) iff (A ∪ B)′ = ℂ1 by the double commutant theorem; same instances
--   - encoding: S(X)_Ω, the von Neumann entropy of the reduced state on the type I factor X → vnEntropy: infimum over maximal orthogonal families {e} of minimal projections of X of Σ_e η(⟨Ω, e Ω⟩), η(t) = −t log t, natural log; for finite factors converted to ℝ; reason: the Shannon entropy of the diagonal of ρ in an orthonormal basis is ≥ S(ρ) with equality in an eigenbasis; the value is S(ρ) on every type I factor and finite (≤ log k) on finite ones
-- source:
--   arXiv:2609.13550v2, Eq. (33), p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_9d.hex_ab.Def_HaagEntropic_Setting

/-!
Eq. (33) of Liu and van Luijk, arXiv:2609.13550v2, p. 10.
-/

namespace HaagEntropic

/-- Eq. (33) (p. 10): for a unit vector `Ω` (a pure global state) and `m ≤ n`, the conditional
mutual information (usual form (32)) is invariant under exchanging `A ↔ B`:
`I(D_m : C_n | A_{m,n})_Ω = I(D_m : C_n | B_{m,n})_Ω`. -/
theorem eq_33 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hAB : IsHaagSetting A B) (m n : ℕ) (hmn : m ≤ n)
    (Ω : H) (hΩ : ‖Ω‖ = 1) :
    cmiUsual A B m n Ω = cmiUsual B A m n Ω := by sorry

end HaagEntropic
