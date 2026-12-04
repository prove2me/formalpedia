-- Prove2me | Theorems.hex_f3.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_capGens_deg
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.capGens_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:29:29.70978+00:00
-- url     : https://prove2.me/theorems/f397cf91-28c1-5904-a957-88bdd362bccc
-- title:
--   Cap WP: cap Gens deg
-- statement:
--   The Cap WP construction uses the cap Gens deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L217-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L217-L221

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
variable {k r : ℕ}
variable {t : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.capGens_deg (Zg : Fin t → Fin t → B.Mat k r) (σ : Equiv.Perm (Fin t)) :
    ∀ gn ∈ capGens Zg σ, gn.1.natDegree ≤ 1 := by sorry
