-- Prove2me | Theorems.hex_fb.hex_dd.Thm_IDPDilation_exists_solution_at_center
-- name    : IDPDilation.exists_solution_at_center
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:40.202371+00:00
-- url     : https://prove2.me/theorems/fbdd08b9-680c-5428-af77-fc5ed7732178
-- title:
--   A zero-sum family of grid solutions forces an integral solution at the center (Ligthart, proof of Lemma 17)
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ be $m\times n$, $r\in\mathbb Z^m$, and let $M=cN$ be a multiple of $N$. Suppose $k\ge1$, and that $x_1,\dots,x_k\in\mathbb Z^n$ and $w_1,\dots,w_k\in\mathbb Z^m$ satisfy
--
--   $$Ax_i=r+M\,w_i\quad(i\in[k]),\qquad w_1+\dots+w_k=0 .$$
--
--   Then the system $Ax=r$ has an integral solution:
--
--   $$\exists\,x^*\in\mathbb Z^n:\quad Ax^*=r .$$
--
--   The average $\frac1k\sum_ix_i$ is a fractional solution at $r$. The statement says that, for classes with the IDP after a dilation, integrality of the solution set at $r$ comes for free. In Ligthart's proof of periodic convexity (Lemma 17), this provides the dummy point $x^*$ needed to pad multisets of solutions to cardinality $2^\ell$ in Claim 17.1. In the source, $w_i=[\tilde z_i;0]$.
--
--   **Formalization Note** The offsets $w_i$ are arbitrary integer vectors in $\mathbb Z^m$; the source's $[\tilde z_i;0]$ is a special case.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 18, proof of Lemma 17, paragraph 'We now first argue that there exists an integral solution x* ∈ Z^n to Ax* = r' (uses Observation 5 / the IDP of the dilated polyhedron after inverting column signs; M a multiple of N).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem exists_solution_at_center (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r : Fin m → ℤ) (c k : ℕ) (hk : 0 < k)
    (x : Fin k → Fin n → ℤ) (w : Fin k → Fin m → ℤ) (hw : ∑ i, w i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((c * N : ℕ) : ℤ) • w i) :
    ∃ xs : Fin n → ℤ, (fun a => ∑ j, A a j * xs j) = r := by sorry

end IDPDilation
