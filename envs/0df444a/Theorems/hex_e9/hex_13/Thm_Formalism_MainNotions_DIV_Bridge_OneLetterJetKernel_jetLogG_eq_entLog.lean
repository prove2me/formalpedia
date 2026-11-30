-- Prove2me | Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetLogG_eq_entLog
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetLogG_eq_entLog
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:48:40.878745+00:00
-- url     : https://prove2.me/theorems/e9130ebd-fb9f-5b43-a871-49409370f97a
-- title:
--   One Letter Jet Kernel: jet Log G eq ent Log
-- statement:
--   The One Letter Jet Kernel construction uses the jet Log G eq ent Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L17-L26

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetLogG_eq_entLog (l d N0 N1 : ℕ) [Fact l.Prime] [NeZero d] (v : ZV d N0 N1) :
    Formalism.BasicNotions.jetLogG l d (β := Fin N0 × Fin N1) v = entLog (K := ℂ_[l]) l v := by sorry
