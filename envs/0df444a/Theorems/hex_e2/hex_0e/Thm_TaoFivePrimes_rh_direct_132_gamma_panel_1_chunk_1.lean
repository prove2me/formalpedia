-- Prove2me | Theorems.hex_e2.hex_0e.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_1_chunk_1
-- name    : TaoFivePrimes.rh_direct_132_gamma_panel_1_chunk_1
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:09:11.523749+00:00
-- url     : https://prove2.me/theorems/e20e6ccb-5786-4ba3-96bc-9d4635742522
-- title:
--   Height-132 phase correlations: panel 1, indices 20–39
-- statement:
--   For panel index $i=1$, let $\Gamma_{i,m}$ be the published finite Gaussian-integer phase convolution, and let $G_{i,m}$ be its stored candidate value. For all $m\in[20,39]$,
--
--   $$
--   G_{i,m}=\Gamma_{i,m}.
--   $$
--
--   This is an exact arithmetic certificate for twenty coefficients of one panel; its relation to the quadrature rule is separate.
-- source:
--   Exact phase convolution built on the published theta-jet correlation data of sometik179, with theta/Mellin foundations due to Gabewhigham.

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_b9.hex_08.Def_TaoFivePrimes_RHDirect132GammaData0
import Mathlib

theorem TaoFivePrimes.rh_direct_132_gamma_panel_1_chunk_1 : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 1 (20+m.val),
      RHDirect132Integer.gammaIm 1 (20+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData0.getD 1 []).getD (20+m.val) (0,0)) := by sorry
