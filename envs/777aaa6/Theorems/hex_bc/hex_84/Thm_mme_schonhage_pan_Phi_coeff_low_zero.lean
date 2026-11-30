-- Prove2me | Theorems.hex_bc.hex_84.Thm_mme_schonhage_pan_Phi_coeff_low_zero
-- name    : mme_schonhage_pan_Phi_coeff_low_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-08-24T03:54:15.435031+00:00
-- url     : https://prove2.me/theorems/bc8418e3-d846-4af2-9b5a-9ea9963fc2e3
-- title:
--   The Pan polynomial family vanishes below order 12
-- statement:
--   For every field $K$, every coefficient of the explicit 156-slot Schönhage–Pan polynomial tensor family $\Phi_K$ in degrees $0,1,\ldots,11$ is zero. This is the cancellation half of the characteristic-free order-12 degeneration certificate.
-- source:
--   Victor Y. Pan, New combinations of methods for the acceleration of matrix multiplications, Computers & Mathematics with Applications 7 (1981), Appendix p. 125 (PDF p. 53), Tables 19.3''–19.9.

import Definitions.hex_1f.hex_74.Def_mme_schonhage_pan_certificate
open MME
universe u

theorem mme_schonhage_pan_Phi_coeff_low_zero
    {K : Type u} [Field K] (n : ℕ) (hn : n < 12) :
    (PanLeanBridge.Phi (K := K)).coeff n = 0 := by sorry
