-- Prove2me | Theorems.hex_eb.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_evQ_sum
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.evQ_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:07.46182+00:00
-- url     : https://prove2.me/theorems/ebf63ead-b8e1-53eb-85eb-820082270ec4
-- title:
--   SA: ev Q sum
-- statement:
--   The SA construction uses the ev Q sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L327-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L327-L337

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.evQ_sum (P : M.Par) {ι : Type*} (s : Finset ι) (g : ι → (DQ P).R) (q : Qp P.r P.TT) :
    MA.evQ P (∑ i ∈ s, g i) q = ∑ i ∈ s, MA.evQ P (g i) q := by sorry
