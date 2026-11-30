-- Prove2me | Theorems.hex_ff.hex_08.Thm_Formalism_MainNotions_DIV_Proofs_top2c2_wj_nonneg
-- name    : Formalism.MainNotions.DIV.Proofs.top2c2_wj_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:38.560435+00:00
-- url     : https://prove2.me/theorems/ff0896e2-382b-5970-a852-8498e90e6492
-- title:
--   Proofs: top2c2 wj nonneg
-- statement:
--   The Proofs construction uses the top2c2 wj nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/UniformSizeBoundOfOpenFamily.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/UniformSizeBoundOfOpenFamily.lean#L12-L25

import Mathlib
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Proofs.top2c2_wj_nonneg {D : D7} (L : SizeData₂ D) (j : ℕ) (τ : D.what₂.Tau) : 0 ≤ wj D j τ := by sorry
