-- Prove2me | Theorems.hex_e7.hex_e1.Thm_HypersmoothCounterexamples_Comparisons_missingPlaneReduction
-- name    : HypersmoothCounterexamples.Comparisons.missingPlaneReduction
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:14.507098+00:00
-- url     : https://prove2.me/theorems/e7e11402-d2bc-427a-ab7f-08b868a192c4
-- title:
--   Lemma 7.3 — Dimension lowering from a missing affine level
-- statement:
--   A set of sites is cofinal when it meets every translated orthant. The relation $C_{D-1}$ is the full Cantor-alphabet shift in dimension $D-1$.
--
--   Let $T$ be a free Borel $\mathbb N^D$-action, $D\ge2$, with a Borel family
--   of sets $M(x)\subseteq\mathbb N^D$ such that
--   $M(T^a x)=\{u:a+u\in M(x)\}$. Let $L:\mathbb Z^D\to\mathbb Z$ be a linear
--   form with coefficients of both signs. On the invariant Borel set
--   where $M(x)$ is cofinal and $M(x)\cap L^{-1}(m)$ is noncofinal for
--   every $m\in\mathbb Z$, the common-future relation reduces to $C_{D-1}$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 7.3 (lem:missing-plane), TeX line 958

import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

theorem HypersmoothCounterexamples.Comparisons.missingPlaneReduction
    (D : ℕ) (hD : 2 ≤ D) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) := by sorry
