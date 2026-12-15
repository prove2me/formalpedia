-- Prove2me | Theorems.hex_fb.hex_7f.Thm_ElliottHalberstam_eC_neg
-- name    : ElliottHalberstam.eC_neg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:53.595338+00:00
-- url     : https://prove2.me/theorems/fb7f7ebe-c78c-5414-815d-45b137c4bc18
-- title:
--   e(-x) is the conjugate of e(x)
-- statement:
--   For real $x$, $$e(-x)=\overline{e(x)},$$ where $e(x)=\exp(2\pi i x)$.
--
--   **Role.** Classical large sieve material from the ErdosMath repository's ElliottHalberstam formalisation, used here by the hybrid large sieve in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L45-L47

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Mathlib

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by sorry
