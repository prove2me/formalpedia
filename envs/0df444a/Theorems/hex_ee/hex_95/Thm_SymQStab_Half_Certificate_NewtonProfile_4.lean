-- Prove2me | Theorems.hex_ee.hex_95.Thm_SymQStab_Half_Certificate_NewtonProfile_4
-- name    : SymQStab.Half.Certificate.NewtonProfile_4
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:19.625525+00:00
-- url     : https://prove2.me/theorems/ee95bd60-6fbe-5f72-9d4d-75c74b1da39d
-- title:
--   Analytic bounds for the exact Newton map
-- statement:
--   Analytic bounds for the exact Newton map. These estimates form the analytic part of the soundness proof for the certified Gaussian-profile evaluator used in the compact high-correlation comparison.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/NewtonOk.lean#L1576-L2143

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases
import Definitions.hex_69.hex_8a.Def_YuHalf_Profile_NewtonFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

theorem SymQStab.Half.Certificate.NewtonProfile_4 :
    (∀ {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x), exactNewton eStar x ≤ eStar) ∧
    (∀ {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2), eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2) ∧
    (∀ {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10), eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2) ∧
    (∀ {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1), eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D) ∧
    (∀ {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P) := by sorry
