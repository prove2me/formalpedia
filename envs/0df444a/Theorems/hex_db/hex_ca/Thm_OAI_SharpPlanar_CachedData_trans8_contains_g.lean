-- Prove2me | Theorems.hex_db.hex_ca.Thm_OAI_SharpPlanar_CachedData_trans8_contains_g
-- name    : OAI.SharpPlanar.CachedData.trans8_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T20:53:13.747208+00:00
-- url     : https://prove2.me/theorems/dbcaef3b-bd4e-4d9c-9221-15e285801da3
-- title:
--   OAI.SharpPlanar.CachedData.trans8_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.trans8_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma trans8_contains_g (j : Fin 6) (i k : Fin 16) :
--       (trans8 j i k).Contains (Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(8:ℕ)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.z` (definitions bundle `OAIQ098G001` of this split); `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.CachedData.trans8` (definitions bundle `OAIQ098G363` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein9.N0_left.t12_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_left.t13_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_left.t2_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_right.t8_contains_g`, `OAI.SharpPlanar.CachedData.hk9_1_5_contains_g`, `OAI.SharpPlanar.CachedData.kernel9_0_contains_g`, `OAI.SharpPlanar.CachedData.kernel9_1_contains_g`, `OAI.SharpPlanar.CachedData.trans10_contains_g`, `OAI.SharpPlanar.Numerical.lentry7_0_contains_g` and `OAI.SharpPlanar.Numerical.lentry7_1_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers10.lean (declaration OAI.SharpPlanar.CachedData.trans8_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_0d.hex_16.Def_OAIQ098G363

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma trans8_contains_g (j : Fin 6) (i k : Fin 16) :
    (trans8 j i k).Contains (Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(8:ℕ))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
