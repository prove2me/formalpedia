-- Prove2me | Theorems.hex_e8.hex_90.Thm_Auto_aux_modulated_profile_le
-- name    : Auto.aux_modulated_profile_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:28.409648+00:00
-- url     : https://prove2.me/theorems/e8907d2e-45c2-490f-8340-4240bc2287ab
-- title:
--   Auto: aux modulated profile le
-- statement:
--   For `Auto.meanValueBumpEstimate` and `meanValueBumpEstimate`,
--    this lifts the
--   weighted small-translation product estimates from the Fourier support interval to the two
--   supremum profiles used by inverse-Fourier decay.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5129-L5244
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5129-L5244

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_modulated_profile_le (N : ℕ) (rhoHat : ℝ → ℂ)
    (hrhoHat : ContDiff ℝ N rhoHat) (hrhoHatSupport : HasCompactSupport rhoHat)
    (hsupp : tsupport rhoHat ⊆ Set.Icc (-1) 1) (y : ℝ)
    (hsmall : 2 * Real.pi * |y| ≤ 1) :
    max
        (sSup (Set.range fun xi : ℝ =>
          ‖rhoHat xi * ((Real.fourierChar (xi * y)).1 - 1)‖))
        ((2 * Real.pi)⁻¹ ^ N *
          sSup (Set.range fun xi : ℝ =>
            ‖iteratedDeriv N
              (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) xi‖)) ≤
      (1 + (2 * Real.pi)⁻¹) ^ N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu rhoHat u‖)) N *
        (2 * Real.pi * |y|) := by sorry
