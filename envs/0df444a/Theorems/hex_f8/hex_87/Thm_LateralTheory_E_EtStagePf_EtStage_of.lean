-- Prove2me | Theorems.hex_f8.hex_87.Thm_LateralTheory_E_EtStagePf_EtStage_of
-- name    : LateralTheory.E.EtStagePf.EtStage_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:12:04.74262+00:00
-- url     : https://prove2.me/theorems/f8874768-0acc-5dcf-bcb7-f5b2e6a6ae00
-- title:
--   Et Stage Pf: Et Stage of
-- statement:
--   The Et Stage Pf construction uses the Et Stage of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtStagePf.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtStagePf.lean#L33-L51

import Definitions.hex_27.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_SpreadOf
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_4e.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_EtStagePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.EtStagePf

theorem LateralTheory.E.EtStagePf.EtStage_of : LateralTheory.E.SpreadPf.Cut.EtStage := by sorry
