-- Prove2me | Theorems.hex_f3.hex_91.Thm_Young_Hybrid_dualFac0_eq
-- name    : Young.Hybrid.dualFac0_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:44:31.879924+00:00
-- url     : https://prove2.me/theorems/f39113fc-9f34-5dd7-adcf-fbc53d8be3f5
-- title:
--   Lemma dualFac0_eq (module DualMobius)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem dualFac0_eq {q M : ℕ} [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) :
--       dualFac0 q M χs u N s = dualFacH q M (H0 M χs u) u N s
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dual_shift0`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualMobius`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualMobius.lean#L239-L241

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.dualFac0_eq {q M : ℕ} [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) :
    dualFac0 q M χs u N s = dualFacH q M (H0 M χs u) u N s := by sorry
