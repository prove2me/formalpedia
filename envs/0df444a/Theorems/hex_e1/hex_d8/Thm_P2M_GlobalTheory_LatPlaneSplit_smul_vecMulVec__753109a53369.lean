-- Prove2me | Theorems.hex_e1.hex_d8.Thm_P2M_GlobalTheory_LatPlaneSplit_smul_vecMulVec__753109a53369
-- name    : P2M_GlobalTheory_LatPlaneSplit_smul_vecMulVec__753109a53369
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:44:34.323929+00:00
-- url     : https://prove2.me/theorems/e1d8b217-f6fc-5640-8ee5-8fe8772022ef
-- title:
--   P2 M Global Theory Lat Plane Split smul vec Mul Vec  753109a53369: P2 M Global Theory Lat Plane Split smul vec Mul Vec  753109a53369
-- statement:
--   The P2 M Global Theory Lat Plane Split smul vec Mul Vec  753109a53369 construction uses the P2 M Global Theory Lat Plane Split smul vec Mul Vec  753109a53369 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L22-L26

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LatPlaneSplit

theorem P2M_GlobalTheory_LatPlaneSplit_smul_vecMulVec__753109a53369 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {m k : ℕ} (c : AF F) (x : Fin m → AE F E) (w : Fin k → AE F E) :
    c • Matrix.vecMulVec x w = Matrix.vecMulVec x (c • w) := by sorry

alias «GlobalTheory».«LatPlaneSplit».«smul_vecMulVec'» := P2M_GlobalTheory_LatPlaneSplit_smul_vecMulVec__753109a53369
