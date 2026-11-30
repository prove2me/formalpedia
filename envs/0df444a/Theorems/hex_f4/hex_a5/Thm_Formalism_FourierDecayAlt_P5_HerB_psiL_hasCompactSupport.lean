-- Prove2me | Theorems.hex_f4.hex_a5.Thm_Formalism_FourierDecayAlt_P5_HerB_psiL_hasCompactSupport
-- name    : Formalism.FourierDecayAlt.P5.HerB.psiL_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:54:56.713666+00:00
-- url     : https://prove2.me/theorems/f4a5c919-d0f2-54ca-91c2-e904db1d7d57
-- title:
--   Her B: psi L has Compact Support
-- statement:
--   The Her B construction uses the psi L has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L97-L101

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.psiL_hasCompactSupport (n : ℕ) : HasCompactSupport (psiL n) := by sorry
