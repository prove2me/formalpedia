-- Prove2me | Theorems.hex_f6.hex_95.Thm_LateralTheory_EtaleTrace_Cov_RatPtIn_of
-- name    : LateralTheory.EtaleTrace.Cov.RatPtIn_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:04.391212+00:00
-- url     : https://prove2.me/theorems/f69565c8-f597-5012-b239-9517a01a85ce
-- title:
--   Cov: Rat Pt In of
-- statement:
--   The Cov construction uses the Rat Pt In of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/RatPtInPf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/RatPtInPf.lean#L9-L17

import Definitions.hex_4e.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_FibrePf
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Definitions.hex_4c.hex_85.Def_Development_EtaleCohomology_EtaleTrace_RatPtInPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.RatPtIn_of : RatPtIn := by sorry
