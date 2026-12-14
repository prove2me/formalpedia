-- Prove2me | Theorems.hex_fd.hex_30.Thm_PoincareFormalization_hurewiczMap_bijective
-- name    : PoincareFormalization.hurewiczMap_bijective
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-14T04:25:55.896992+00:00
-- url     : https://prove2.me/theorems/fd304179-5828-53db-b59d-e500c5e3e6e2
-- title:
--   Hurewicz theorem: bijectivity of the geometric Hurewicz map for $(n-1)$-connected spaces
-- statement:
--   This is the absolute Hurewicz isomorphism theorem in degree $n \ge 2$ at the underlying set-bijection level.
--
--   Let $n \ge 2$ be an integer, and let $(X, x)$ be an $(n - 1)$-connected pointed topological space, meaning that $\pi_k(X, x)$ has at most one element for every $0 \le k < n$ (in particular, $X$ is path-connected relative to $x$ and its homotopy groups vanish in degrees $1 \le k < n$). Let $\alpha \in H_n(S^n; \mathbb{Z})$ be a $\mathbb{Z}$-module generator of the top integral singular homology group $H_n(S^n; \mathbb{Z})$, so that $\mathbb{Z} \cdot \alpha = H_n(S^n; \mathbb{Z})$. Then the geometric Hurewicz map
--
--   $$
--   h_{\alpha} : \pi_n(X, x) \longrightarrow H_n(X; \mathbb{Z})
--   $$
--
--   is bijective.
--
--   In algebraic topology and the formalization of the Poincaré conjecture, bijectivity of the Hurewicz map identifies the first non-trivial homotopy group of a simply connected space with its integral singular homology group and guarantees that every homology class in $H_n(X; \mathbb{Z})$ is spherical.
--
--   **Formalization Note** The connectivity hypothesis `(n - 1)`-connectedness is expressed uniformly for all `k < n` via `Subsingleton (HomotopyGroup.Pi k X x)`, matching Mathlib's convention where `HomotopyGroup.Pi 0 X x` is the path-component quotient `ZerothHomotopy X`; the generator hypothesis on $\alpha$ is `Submodule.span ℤ {α} = ⊤`.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.2, Theorem 4.32 (Hurewicz theorem), p. 366, and Theorem 4.37, p. 371

import Definitions.hex_5d.hex_16.Def_PoincareFormalization_HurewiczMap

set_option autoImplicit false

namespace PoincareFormalization

theorem hurewiczMap_bijective
    (n : ℕ) (hn : 2 ≤ n) (X : Type) [TopologicalSpace X] (x : X)
    (hconn : ∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k X x))
    (α : SP4Homology.H n (SphereN n))
    (hα : Submodule.span ℤ {α} = ⊤) :
    Function.Bijective (hurewiczMap n (Nat.le_of_succ_le hn) (X := X) (x := x) α) := by
  sorry

end PoincareFormalization
