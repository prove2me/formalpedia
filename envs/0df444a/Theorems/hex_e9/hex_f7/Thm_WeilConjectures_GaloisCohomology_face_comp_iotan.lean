-- Prove2me | Theorems.hex_e9.hex_f7.Thm_WeilConjectures_GaloisCohomology_face_comp_iotan
-- name    : WeilConjectures.GaloisCohomology.face_comp_iotan
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:44:13.114008+00:00
-- url     : https://prove2.me/theorems/e9f77659-6409-523d-8608-41d302a82540
-- title:
--   Face maps of the Amitsur complex commute with the coface maps of B
-- statement:
--   Let $B/A$ be a field extension with Galois group $G$, $R_n$ the ring of functions $G^n\to B$, $\iota_k:B\to R_n$ the maps $\iota_k(b)(g)=g_0\cdots g_{k-1}(b)$, and $\partial_i:R_n\to R_{n+1}$ the face maps. For $i\le n+1$ and $k\le n$, $$\partial_i\circ\iota_k=\iota_{\delta_i(k)},$$ where $\delta_i(k)$ is $k$ if $k<i$ and $k+1$ otherwise (`Fin.succAbove`).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c8.hex_87.Def_WeilConjectures_GaloisCohomology_AmitsurComplex

open WeilConjectures
open WeilConjectures.GaloisCohomology
open CategoryTheory Limits
variable (A B : Type) [Field A] [Field B] [Algebra A B]

theorem WeilConjectures.GaloisCohomology.face_comp_iotan (n : ℕ) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (face A B n i).comp (ιn A B n k) = ιn A B (n + 1) (i.succAbove k) := by sorry
