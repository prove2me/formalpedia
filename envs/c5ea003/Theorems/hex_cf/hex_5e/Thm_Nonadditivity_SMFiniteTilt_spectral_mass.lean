-- Prove2me | Theorems.hex_cf.hex_5e.Thm_Nonadditivity_SMFiniteTilt_spectral_mass
-- name    : Nonadditivity.SMFiniteTilt.spectral_mass
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:25:56.260509+00:00
-- url     : https://prove2.me/theorems/cf5ea791-17d6-531d-a825-a4f9b3a37591
-- title:
--   Every function of the completely twirled state has the same expectation in the input
-- statement:
--   Every function of the completely twirled state has the same expectation in the input.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltEigen.lean#L12-L36

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_68.hex_b4.Def_CapacityGap_SMFiniteTiltMatrix

/-! Spectral moments of the full displacement average. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Matrix Channels
open scoped Matrix MatrixOrder ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]
local notation "Mat" => Matrix d d ℂ

theorem Nonadditivity.SMFiniteTilt.spectral_mass (U : G → unitary Mat)
    (hm : ∀ y z X, Collision.translate U y (Collision.translate U z X) = Collision.translate U (y+z) X)
    (X : Mat) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) :
    ∑ i, X i i * (f (b i) : ℂ) = ∑ i, (b i : ℂ) * (f (b i) : ℂ) := by sorry
