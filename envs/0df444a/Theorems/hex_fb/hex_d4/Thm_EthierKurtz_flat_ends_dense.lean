-- Prove2me | Theorems.hex_fb.hex_d4.Thm_EthierKurtz_flat_ends_dense
-- name    : EthierKurtz.flat_ends_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:56:39.904629+00:00
-- url     : https://prove2.me/theorems/fbd4c58e-34e8-59aa-b247-bc9dbc2ce717
-- title:
--   Functions flat near the endpoints are dense in $C([r_0,r_1])$
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$ and let $\bar I=[r_0,r_1]$ be the compact interval of the extended real line. Call $h'\in C(\bar I)$ **flat near the endpoints** if there exist real numbers $c\le d$ with $r_0<c$, $d<r_1$, and a function $\varphi\in C^2(\mathbb R)$ that is constant on $(-\infty,c]$ and on $[d,\infty)$, such that
--
--   $$
--   h'(x)=\varphi(x)\ \ (x\in\bar I\cap\mathbb R),\qquad h'(x)=\varphi(c)\ \ (x\le c),\qquad h'(x)=\varphi(d)\ \ (x\ge d).
--   $$
--
--   The theorem states that such functions are dense: for every $h\in C(\bar I)$ and every $\varepsilon>0$ there is a function $h'$ flat near the endpoints with
--
--   $$
--   \|h'-h\|_\infty<\varepsilon .
--   $$
--
--   Functions of this kind are smooth in the interior and locally constant at both ends, so they satisfy every Feller boundary condition trivially. This makes them a convenient dense class for the domain and range conditions of the Hille–Yosida/Feller generation theorem for one-dimensional diffusions (Ethier–Kurtz, Chapter 8, Theorem 1.1).
--
--   **Formalization Note** Points of $\bar I$ are elements of `Set.Icc r₀ r₁` in `EReal`. The real points of $\bar I$ are written $\langle y, h_y\rangle$, and the endpoint behaviour is stated through the comparisons $x\le c$ and $d\le x$ in `EReal`.
-- source:
--   Stone-Weierstrass theorem for C(X) with X compact (e.g. Rudin, Principles of Mathematical Analysis, Theorem 7.32); used for the domain and range conditions in Ethier and Kurtz, Markov Processes (Wiley 1986), Chapter 8, proof of Theorem 1.1, pp. 366-367.

import Mathlib

open Filter
open scoped Topology

namespace EthierKurtz

theorem flat_ends_dense (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (h : C(Set.Icc r₀ r₁, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (h' : C(Set.Icc r₀ r₁, ℝ)) (φ : ℝ → ℝ) (c d : ℝ),
      r₀ < (c : EReal) ∧ c ≤ d ∧ (d : EReal) < r₁ ∧ ContDiff ℝ 2 φ ∧
      (∀ y, y ≤ c → φ y = φ c) ∧ (∀ y, d ≤ y → φ y = φ d) ∧
      (∀ x : Set.Icc r₀ r₁, x.1 ≤ (c : EReal) → h' x = φ c) ∧
      (∀ x : Set.Icc r₀ r₁, (d : EReal) ≤ x.1 → h' x = φ d) ∧
      (∀ (y : ℝ) (hy : (y : EReal) ∈ Set.Icc r₀ r₁), h' ⟨y, hy⟩ = φ y) ∧
      ‖h' - h‖ < ε := by sorry
