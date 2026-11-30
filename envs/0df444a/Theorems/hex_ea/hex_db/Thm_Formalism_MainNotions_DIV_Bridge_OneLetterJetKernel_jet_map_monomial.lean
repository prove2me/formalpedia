-- Prove2me | Theorems.hex_ea.hex_db.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jet_map_monomial
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jet_map_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:21.349331+00:00
-- url     : https://prove2.me/theorems/eadbb9e6-87c8-5e51-abec-ccfaee35012e
-- title:
--   One Letter Jet Kernel: jet map monomial
-- statement:
--   The One Letter Jet Kernel construction uses the jet map monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L450-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L450-L481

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
variable (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jet_map_monomial (μ : product_zeroth_first_parts.XZ (ZMod 1) N0 N1 →₀ ℕ) (c : ℤ) :
    psi1 N0 N1 l (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial ((Finsupp.sumFinsuppEquivProdFinsupp μ).2.embDomain (prEquiv N0 N1).toEmbedding)
        (MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).1 (c : ℂ_[l])) := by sorry
