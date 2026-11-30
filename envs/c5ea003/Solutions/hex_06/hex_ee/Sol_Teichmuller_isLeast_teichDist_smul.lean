-- Prove2me | solution 1 for Teichmuller.isLeast_teichDist_smul
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T21:16:35.94957+00:00
-- url     : https://prove2.me/submissions/9b88681d-db9a-4508-bc33-2f8e34599e55

-- Sol generated from Geometry/Teichmuller/TranslationLength.lean
import Mathlib
import Definitions.hex_53.hex_bf.Def_Geometry_Teichmuller_TorusSpace
import Definitions.hex_c2.hex_b2.Def_Geometry_Teichmuller_TranslationLength
import Theorems.hex_2d.hex_b4.Thm_Teichmuller_cosh_two_log_stretch
import Theorems.hex_7c.hex_f1.Thm_Teichmuller_isLeast_dist_smul
import Theorems.hex_51.hex_66.Thm_Teichmuller_one_lt_stretch
import Theorems.hex_98.hex_88.Thm_Teichmuller_teichDist_eq_half_dist
/-
# Displacement of Möbius transformations and Teichmüller translation lengths

This file proves an exact **displacement identity** for the action of `SL(2, R)` (`R` any
commutative ring mapping to `ℝ`; in practice `ℝ` or `ℤ`) on the upper half plane: for
`g = !![a, b; c, d]` of determinant `1` and `z = x + i y ∈ ℍ`,

    cosh (dist z (g • z)) = ((a + d)² - 2)/2 + (c (x² + y²) - (a - d) x - b)² / (2 y²) .

The identity is sharp: the second term is a square divided by a positive number, so the
displacement of `g` is minimized exactly on the *axis* `c(x²+y²) - (a-d)x - b = 0`, which is a
nonempty subset of `ℍ` precisely when `g` is hyperbolic (`|tr g| > 2`).  This gives the
**translation length**

    inf_z dist (z, g z) = arcosh (((tr g)² - 2)/2) = 2 log λ(g),
    λ(g) = (|tr g| + √((tr g)² - 4)) / 2 ,

attained on the axis.  Translated through `Teichmuller.teichDist_eq_half_dist`, this is the
torus case of the classical theorem of Bers: **the minimal Teichmüller displacement of an
Anosov mapping class equals the logarithm of its stretch factor**,

    min_τ d_T (τ, g · τ) = log λ(g) ,

where `λ(g)` is the larger eigenvalue of `g`, i.e. the dilatation of the associated Anosov
diffeomorphism of the torus.

Main results:

* `Teichmuller.cosh_dist_smul` : the displacement identity;
* `Teichmuller.exists_axis_point` : the axis is nonempty for hyperbolic `g`;
* `Teichmuller.isLeast_dist_smul` : the hyperbolic translation length is attained and equals
  `arcosh (((tr g)² - 2)/2)`;
* `Teichmuller.isLeast_teichDist_smul` : the Teichmüller translation length of an Anosov
  mapping class of the torus equals `log λ(g)`.

-- !-- Lab Notes -- !--
Hypothesizer: the displacement function `z ↦ dist (z, g z)` of a Möbius transformation should
be *exactly* a perfect square over `2y²` plus a constant determined only by the trace — a purely
algebraic statement of the classification elliptic/parabolic/hyperbolic.
Experimenter: writing `P(z) = c z² - (a-d) z - b` (the numerator of `g z - z`), the experiment
`|P(z)|² - y² ((tr g)² - 4) = (c(x²+y²) - (a-d)x - b)²` is a polynomial identity modulo
`ad - bc = 1`, verified by `linear_combination (-4 y²) (det - 1)`.  Analyst: the "constant"
`((tr g)² - 2)/2` is `cosh` of the translation length, so the trace alone determines the
translation length — the cross-domain payoff is that the *arithmetic* of the trace of an
integer matrix computes a *metric* invariant of the moduli space of tori.
-/

open Teichmuller

open Complex UpperHalfPlane Matrix MatrixGroups



variable {R : Type*} [CommRing R] [Algebra R ℝ]








variable {g : SL(2, R)}






theorem arcosh_eq_two_log_stretch (ht : 2 < |tr g|) :
    Real.arcosh ((tr g ^ 2 - 2) / 2) = 2 * Real.log (stretch g) := by
  have hlog : 0 ≤ Real.log (stretch g) := Real.log_nonneg (one_lt_stretch ht).le
  rw [← cosh_two_log_stretch ht, Real.arcosh_cosh (by linarith)]















open Teichmuller in
theorem solution(ht : 2 < |tr g|) :
    IsLeast {r : ℝ | ∃ τ : ℍ, r = teichDist τ (g • τ)} (Real.log (stretch g)) := by
  obtain ⟨⟨z₀, hz₀⟩, hlb⟩ := isLeast_dist_smul ht
  constructor
  · refine ⟨z₀, ?_⟩
    rw [teichDist_eq_half_dist, ← hz₀, arcosh_eq_two_log_stretch ht]
    ring
  · rintro r ⟨τ, rfl⟩
    have hd : Real.arcosh ((tr g ^ 2 - 2) / 2) ≤ dist τ (g • τ) := hlb ⟨τ, rfl⟩
    rw [arcosh_eq_two_log_stretch ht] at hd
    rw [teichDist_eq_half_dist]
    linarith
