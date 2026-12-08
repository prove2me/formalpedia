-- Prove2me | Theorems.hex_de.hex_3f.Thm_P2M_GlobalTheory_PlaneParabolic_mat_mul__c51828166aef
-- name    : P2M_GlobalTheory_PlaneParabolic_mat_mul__c51828166aef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:48:08.99716+00:00
-- url     : https://prove2.me/theorems/de3f95ac-0539-59c3-9ceb-fc212ac4a36c
-- title:
--   P2 M Global Theory Plane Parabolic mat mul  c51828166aef: P2 M Global Theory Plane Parabolic mat mul  c51828166aef
-- statement:
--   The P2 M Global Theory Plane Parabolic mat mul  c51828166aef construction uses the P2 M Global Theory Plane Parabolic mat mul  c51828166aef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryStabilizerIsotropicDecomposition.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryStabilizerIsotropicDecomposition.lean#L16-L16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_94.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLeviDecompositionExistsStatement
import Definitions.hex_fd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLeviDecompositionStatement
import Definitions.hex_3d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerIsotropicDecomposition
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.PlaneParabolic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_PlaneParabolic_mat_mul__c51828166aef {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«PlaneParabolic».«mat_mul'» := P2M_GlobalTheory_PlaneParabolic_mat_mul__c51828166aef
