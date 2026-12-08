-- Prove2me | Theorems.hex_f6.hex_52.Thm_PPSLattice_FiniteCoins_ppsGame_approx_le
-- name    : PPSLattice.FiniteCoins.ppsGame_approx_le
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:26:48.784196+00:00
-- url     : https://prove2.me/theorems/f652dd46-04ef-5298-9661-6a6db95b7576
-- title:
--   Finite-kernel replacement bound for the adaptive PPS experiment
-- statement:
--   If each of the five randomized algorithms of a PPS is replaced by another law with a common per-call one-sided error ε after every randomized Boolean test, then the probability of winning the exact adaptive mission experiment increases by at most (p(λ)+3)ε. The adversary, its activation bound p(λ), and its input and output representations are arbitrary and unchanged.
-- source:
--   Hybrid replacement for the PPS game used to state Theorems 4.13 and 4.26 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_92.hex_4a.Def_PPSLattice_ppsGame

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem ppsGame_approx_le (E E' : PPS) (A : RestrictedDec.Adversary) (lam : ℕ)
    (payload : Bool) (ε : ℝ≥0∞)
    (hCrs : ∀ N, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.gsetup lam N).bind test) b ≤ ((E'.gsetup lam N).bind test) b + ε)
    (hMsk : ∀ N crs, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.mskgen lam N crs).bind test) b ≤ ((E'.mskgen lam N crs).bind test) b + ε)
    (hPk : ∀ N crs i, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.pkEnc lam N crs i).bind test) b ≤ ((E'.pkEnc lam N crs i).bind test) b + ε)
    (hSk : ∀ N crs msk i mu, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.skEnc lam N crs msk i mu).bind test) b ≤ ((E'.skEnc lam N crs msk i mu).bind test) b + ε)
    (hKey : ∀ N crs msk S, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.kgen lam N crs msk S).bind test) b ≤ ((E'.kgen lam N crs msk S).bind test) b + ε) :
    (ppsGame payload E A lam) true ≤ (ppsGame payload E' A lam) true +
      ((A.p.eval lam + 3 : ℕ) : ℝ≥0∞) * ε := by sorry

end PPSLattice.FiniteCoins
