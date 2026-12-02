-- Prove2me | Theorems.hex_f4.hex_4c.Thm_DeGiorgi_one_le_localWeakHarnackBase
-- name    : DeGiorgi.one_le_localWeakHarnackBase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:19.184156+00:00
-- url     : https://prove2.me/theorems/f44c35cb-bed6-551a-9f77-8636bbdf22e5
-- title:
--   De Giorgi: one le local Weak Harnack Base
-- statement:
--   The De Giorgi construction uses the one le local Weak Harnack Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L65-L76
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean#L65-L76

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
set_option autoImplicit false
noncomputable section
open DeGiorgi

theorem DeGiorgi.one_le_localWeakHarnackBase (d : ℕ) [NeZero d] (hd : 2 < (d : ℝ)) :
    1 ≤ localWeakHarnackBase d := by sorry
