-- Prove2me | Theorems.hex_f2.hex_1e.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_torus_invariant_of_teichmuller
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.torus_invariant_of_teichmuller
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:22.899883+00:00
-- url     : https://prove2.me/theorems/f21eee7f-932f-4365-8c1b-c68f5fe34760
-- title:
--   Letter Log Integrality: torus invariant of teichmuller
-- statement:
--   The Letter Log Integrality construction uses the torus invariant of teichmuller property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L71-L81

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.torus_invariant_of_teichmuller (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]) (ζ : ℂ_[l])
    (hζ : IsPrimitiveRoot ζ (l ^ d - 1)) (h : product_zeroth_first_parts.B2 l d be) : MvPowerSeries.subst (torus l ζ) be = be := by sorry
