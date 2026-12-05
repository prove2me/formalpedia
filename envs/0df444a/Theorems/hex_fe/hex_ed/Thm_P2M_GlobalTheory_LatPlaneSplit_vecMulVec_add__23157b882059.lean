-- Prove2me | Theorems.hex_fe.hex_ed.Thm_P2M_GlobalTheory_LatPlaneSplit_vecMulVec_add__23157b882059
-- name    : P2M_GlobalTheory_LatPlaneSplit_vecMulVec_add__23157b882059
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:43:47.88429+00:00
-- url     : https://prove2.me/theorems/feed3b11-d441-5913-af63-d0a3713efbf9
-- title:
--   P2 M Global Theory Lat Plane Split vec Mul Vec add  23157b882059: P2 M Global Theory Lat Plane Split vec Mul Vec add  23157b882059
-- statement:
--   The P2 M Global Theory Lat Plane Split vec Mul Vec add  23157b882059 construction uses the P2 M Global Theory Lat Plane Split vec Mul Vec add  23157b882059 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L28-L30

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

theorem P2M_GlobalTheory_LatPlaneSplit_vecMulVec_add__23157b882059 {R : Type} [CommRing R] {m k : ℕ} (x : Fin m → R) (w w' : Fin k → R) :
    Matrix.vecMulVec x (w + w') = Matrix.vecMulVec x w + Matrix.vecMulVec x w' := by sorry

alias «GlobalTheory».«LatPlaneSplit».«vecMulVec_add'» := P2M_GlobalTheory_LatPlaneSplit_vecMulVec_add__23157b882059
