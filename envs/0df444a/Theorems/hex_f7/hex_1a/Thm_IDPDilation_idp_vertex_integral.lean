-- Prove2me | Theorems.hex_f7.hex_1a.Thm_IDPDilation_idp_vertex_integral
-- name    : IDPDilation.idp_vertex_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:34.222257+00:00
-- url     : https://prove2.me/theorems/f71a6547-3c34-58db-91b8-fb4494c19155
-- title:
--   IDP forces integrality: a rational vertex of a convex set with the IDP is integral
-- statement:
--   Let $Q\subseteq\mathbb R^n$ be a convex set with the integer decomposition property, and let $v$ be a vertex (extreme point) of $Q$. If some positive integer multiple $kv$ ($k\ge1$) of $v$ is an integer vector, then $v$ itself is an integer vector.
--
--   In particular, every rational polyhedron with the IDP is integral. Every vertex of a rational polyhedron is rational, so some multiple of it is integral, and the statement applies to every vertex.
--
--   This is the fact 'integrality of a polyhedron is a necessary condition for it to have the IDP' used in the proof of Lemma 17 of Ligthart. There it produces an integral point of a dilated polyhedron that is known to have the IDP.
--
--   **Formalization Note** Vertices are the platform's `IsVertex` (extreme points), the IDP is the platform predicate `HasIDP`, and integrality of $kv$ is expressed by an integer vector $z$ with $z=kv$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 18: 'Since integrality of a polyhedron is a necessary condition for it to have the IDP, there exists an integral y in Z^n_{>=0} such that ...'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem idp_vertex_integral {n : ℕ} (Q : Set (Fin n → ℝ)) (hconv : Convex ℝ Q)
    (hQ : HasIDP Q) (v : Fin n → ℝ) (hv : IsVertex v Q) (k : ℕ) (hk : 1 ≤ k)
    (z : Fin n → ℤ) (hz : castVec z = (k : ℝ) • v) :
    ∃ y : Fin n → ℤ, castVec y = v := by
  sorry

end IDPDilation
