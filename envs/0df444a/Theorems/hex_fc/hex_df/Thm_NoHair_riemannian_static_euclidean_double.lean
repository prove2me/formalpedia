-- Prove2me | Theorems.hex_fc.hex_df.Thm_NoHair_riemannian_static_euclidean_double
-- name    : NoHair.riemannian_static_euclidean_double
-- status  : Open
-- author  : @Igor Valuev
-- created : 2026-11-23T09:16:49.675194+00:00
-- url     : https://prove2.me/theorems/fcdf46cc-ceeb-49b0-b8f8-be7611964fcd
-- title:
--   Riemannian conformal doubling of static three-dimensional data
-- statement:
--   Start with a three-dimensional one-ended regular static vacuum slice with its spatial field equations, connected totally geodesic horizon, and positive constant surface gravity. Assume the positive half of the conformal double has zero ADM mass and its asymptotically flat end has the stated length lower bound. Given positive-mass rigidity, glue the two conformal metrics along the regular horizon and compactify the negative end. Euclidean coordinates on the double give a global isometry on the physical spatial region and the signed lapse with its two limiting levels and divergence equation.
-- source:
--   P. T. Chruściel, The classification of static vacuum space-times containing an asymptotically flat spacelike hypersurface with compact interior, Class. Quantum Grav. 16 (1999) 661–687, Proposition 3.3 and the static equations (5.4)–(5.6), https://homepage.univie.ac.at/piotr.chrusciel/papers/chrusciel/static.pdf. Bunting and Masood-ul-Alam, Gen. Relativ. Gravit. 19 (1987) 147–154, https://doi.org/10.1007/BF00770326.

import Definitions.hex_74.hex_e3.Def_NoHair_staticHorizonGeometry

open NoHair Set Filter
open scoped ContDiff Manifold Topology

theorem NoHair.riemannian_static_euclidean_double (Ω W : Set ADMPoint) (N : ADMPoint → ℝ) (h : ADMPoint → Matrix (Fin 3) (Fin 3) ℝ)
    (c : RegularRiemannianStaticEnd Ω W N h) (hrigidity : ThreeDimensionalZeroMassRigidity)
    (hpositiveEnd : ∃ R : ℝ, 0 < R ∧
      (∀ x : ADMPoint, R < ‖x‖ → ∀ v : ADMPoint, ‖v‖^2 / 4 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, staticPositiveMetric N h x i j * v i * v j) ∧
      ∀ (γ : ℝ → ADMPoint) (a b : ℝ), a ≤ b → ContDiff ℝ 1 γ →
        (∀ t ∈ Set.Icc a b, R < ‖γ t‖) →
        ‖γ b - γ a‖ ≤ 2 * ∫ t in a..b, Real.sqrt
          (∑ i : Fin 3, ∑ j : Fin 3, staticPositiveMetric N h (γ t) i j * deriv γ t i * deriv γ t j))
    (hmass : Tendsto (staticADMFlux (staticPositiveMetric N h)) atTop (𝓝 0)) :
    ∃ (V : ADMPoint → ℝ) (p : ADMPoint), HasStaticSpatialDoubleChart Ω N h V ∧
      ContDiffOn ℝ 2 V ({0}ᶜ) ∧ (∀ x, x ≠ 0 → -1 < V x) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ x, L < ‖x‖ → |V x - 1| ≤ ε) ∧
      p ≠ 0 ∧ V p = 0 ∧ (∀ x : ADMPoint, x ≠ 0 → V x ≠ 0 →
        ∑ i : Fin 3, fderiv ℝ
          (fun y => (2 / (1 + V y))^2 * fderiv ℝ V y (EuclideanSpace.single i (1:ℝ)))
          x (EuclideanSpace.single i (1:ℝ)) = 0) := by sorry
