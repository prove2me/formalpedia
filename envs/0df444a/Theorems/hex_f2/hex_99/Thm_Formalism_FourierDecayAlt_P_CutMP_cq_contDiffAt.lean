-- Prove2me | Theorems.hex_f2.hex_99.Thm_Formalism_FourierDecayAlt_P_CutMP_cq_contDiffAt
-- name    : Formalism.FourierDecayAlt.P.CutMP.cq_contDiffAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:10:17.195997+00:00
-- url     : https://prove2.me/theorems/f2994d1f-40af-5937-bfd0-4b54d6bee219
-- title:
--   Cut MP: cq cont Diff At
-- statement:
--   The Cut MP construction uses the cq cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPConseq.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPConseq.lean#L103-L112

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_20.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPConseq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
variable {k r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.cq_contDiffAt {U₀ : Set ((Fin r → ℂ) × Q.Mx k r)} {Φ : Q.Fn k r X}
    (h : Q.SmoothFam k r (Fin.last r) U₀ Φ) {c : Fin r → ℂ} {g : Q.Mx k r} (hx : (c, g) ∈ U₀)
    (hg : g ∈ Q.Glev k r (Fin.last r)) : ContDiffAt ℝ ∞ (fun c' => Φ c' g) c := by sorry
