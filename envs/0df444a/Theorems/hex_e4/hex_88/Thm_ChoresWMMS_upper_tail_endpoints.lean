-- Prove2me | Theorems.hex_e4.hex_88.Thm_ChoresWMMS_upper_tail_endpoints
-- name    : ChoresWMMS.upper_tail_endpoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:32:42.909999+00:00
-- url     : https://prove2.me/theorems/e4887cca-7da8-57b0-9e9d-fae476d85c97
-- title:
--   Upper-tail endpoints $E(0)=P$, $E(p_{\max})=0$, $E(z)=\int_z^\infty D$
-- statement:
--   Endpoint values of the upper-tail excess function and its tail-integral representation.
--
--   Let $(p_h)_{h\in M}$ be nonnegative prices on a finite set $M$ of chores, with total $P=\sum_h p_h$. For $z\in\mathbb R$ let
--   $$
--   D(z)=\big|\{h:\ p_h>z\}\big|,\qquad E(z)=\sum_h (p_h-z)^+ .
--   $$
--   Then:
--
--   1. $E(0)=P$;
--   2. $E(z)=0$ whenever $z\ge p_h$ for every $h$ (in particular for $z\ge p_{\max}$);
--   3. for every $z$,
--   $$
--   E(z)=\int_z^{\infty} D(u)\,du .
--   $$
--
--   Items 1 and 2 are eq. (6) of Nguyen, Elbassioni and Rothe, and item 3 is the "in particular" consequence of the upper-tail identity (7) in Lemma 4.5. They are used to express total and capped dual prices through the counting function $D$ in the multiscale dual-price argument for the upper bound $\alpha^\star$.
--
--   **Formalization Note** The integral in item 3 is the Lebesgue integral over the open ray $(z,\infty)$; $D$ is written as the cardinality of `univ.filter (fun h => u < p h)`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Definition 4.4 and eq. (6), p. 7: 'In particular, E(0) = P, E(z) = 0 if z ≥ p_max := max_h p_h'; Lemma 4.5, p. 7: 'In particular, E(z) = ∫_z^∞ D(u) du'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset MeasureTheory

theorem upper_tail_endpoints {M : Type} [Fintype M] (p : M → ℝ) (hp : ∀ h, 0 ≤ p h) :
    ∑ h, max (p h - 0) 0 = ∑ h, p h ∧
    (∀ z : ℝ, (∀ h, p h ≤ z) → ∑ h, max (p h - z) 0 = 0) ∧
    (∀ z : ℝ, ∑ h, max (p h - z) 0 =
      ∫ u in Set.Ioi z, ((univ.filter (fun h => u < p h)).card : ℝ)) := by sorry

end ChoresWMMS
