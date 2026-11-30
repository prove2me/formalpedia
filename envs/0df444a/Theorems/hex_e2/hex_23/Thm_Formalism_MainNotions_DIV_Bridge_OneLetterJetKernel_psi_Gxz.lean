-- Prove2me | Theorems.hex_e2.hex_23.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_psi_Gxz
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.psi_Gxz
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:18:11.873952+00:00
-- url     : https://prove2.me/theorems/e223727a-9349-588c-9be7-f18c522b3f21
-- title:
--   One Letter Jet Kernel: psi Gxz
-- statement:
--   The One Letter Jet Kernel construction uses the psi Gxz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L396-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L396-L416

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

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.psi_Gxz (l : ℕ) [Fact l.Prime] (d N0 N1 : ℕ) [NeZero d] (nu : ZMod d → YoungDiagram)
    (hp : ∀ s (c : Fin ((nu s).rowLen 0)), (nu s).colLen c ≤ N0) (I : product_zeroth_first_parts.ColChoice N1 nu) :
    psi N0 N1 l (product_zeroth_first_parts.Gxz N0 N1 nu I) =
      MvPolynomial.map (MvPolynomial.rename frIdx : MvPolynomial (ZMod d × Fin N0 × Fin N0) ℂ_[l] →ₐ[ℂ_[l]]
        MvPolynomial (ZMod d × ℕ × Fin N0) ℂ_[l]).toRingHom
        (∏ s : ZMod d, minorProd
          (fun (i : Fin N0) (b : Fin N1) =>
            (∑ a : Fin N0, MvPolynomial.C (MvPolynomial.X (s, i, a)) * MvPolynomial.X (s, a, b) :
              MvPolynomial (ZV d N0 N1) (MvPolynomial (ZMod d × Fin N0 × Fin N0) ℂ_[l])))
          (fun c : Fin ((nu s).rowLen 0) => (nu s).colLen c) (hp s) (fun c => ⇑(I s c))) := by sorry
