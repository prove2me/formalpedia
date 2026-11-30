-- Prove2me | Theorems.hex_83.hex_7f.Thm_HypersmoothCounterexamples_Comparisons_hypersmooth_of_planar_observations
-- name    : HypersmoothCounterexamples.Comparisons.hypersmooth_of_planar_observations
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:25.579472+00:00
-- url     : https://prove2.me/theorems/837f7fb4-8ad6-4239-b4ea-eac74080872b
-- title:
--   Lemma 11.1 — Hypersmoothness from countably many planar observations
-- statement:
--   An equivariant binary observation commutes with each forward translate of the action. An eventual period of an observed array is the difference between two equal forward translates.
--
--   Let $T$ be a free Borel $\mathbb N^2$-action. Suppose there are Borel maps
--   $\phi_i$ into binary planar arrays satisfying
--   $\phi_i(T^a x)=T^a\phi_i(x)$ and
--   $\bigcap_i P_{\phi_i(x)}=\{0\}$ for every $x$.
--   Then the common-future relation $E$ of $T$ is hypersmooth.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 11.1 (lem:planar-observations), TeX line 1656

import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.hypersmooth_of_planar_observations
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant 2 => a +ᵥ x))
    (φ : ℕ → X → Quadrant 2 → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hequiv : ∀ (i : ℕ) (a : Quadrant 2) (x : X), φ i (a +ᵥ x) = forward a (φ i x))
    (hperiod : ∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) :
    Hypersmooth (ActionRel (d := 2) (X := X)) := by sorry
