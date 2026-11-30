-- Prove2me | Theorems.hex_ef.hex_31.Thm_GRH_finite_cutoff_square_moebius_moment_series_converges_below_one_half
-- name    : GRH.finite_cutoff_square_moebius_moment_series_converges_below_one_half
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-27T11:17:03.637919+00:00
-- url     : https://prove2.me/theorems/ef3131b5-c5cb-42f0-a8c5-89ef50c32383
-- title:
--   Finite-cutoff square-order Möbius moment series below one half
-- statement:
--   For each fixed positive modulus q, reduced residue a and 0<t<1/2, test the moment at k=j² using only 0≤N≤floor(exp((k+1)³)). Show that these finite maxima, multiplied by t^k/k!, are summable over j. Each individual maximum is over a finite set.
-- source:
--   Finite-window input for the assigned centered bilinear Möbius power bound and the Masullo Riemann hypothesis specialization. The fixed-modulus square-root logarithmic saving establishes a uniform tail estimate beyond the cutoff.

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

theorem GRH.finite_cutoff_square_moebius_moment_series_converges_below_one_half :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun j : ℕ =>
        (⨆ n : Fin (⌊Real.exp ((((j^2:ℕ):ℝ)+1)^3)⌋₊+1),
          GRH.LogMoments.coefficient q a (j^2) n.val) * t^(j^2) / ((j^2).factorial:ℝ)) := by sorry
