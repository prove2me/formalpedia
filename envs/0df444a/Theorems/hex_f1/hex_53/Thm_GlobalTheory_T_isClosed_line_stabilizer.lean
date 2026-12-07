-- Prove2me | Theorems.hex_f1.hex_53.Thm_GlobalTheory_T_isClosed_line_stabilizer
-- name    : GlobalTheory.T.isClosed_line_stabilizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:56.147367+00:00
-- url     : https://prove2.me/theorems/f1539f1e-9358-5228-88c3-03c3aeddd297
-- title:
--   T: is Closed line stabilizer
-- statement:
--   The T construction uses the is Closed line stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedLineStabilizerStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedLineStabilizerStatement.lean#L13-L16

import Mathlib
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedLineStabilizer
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_d9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedLineStabilizerStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosed_line_stabilizer : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (X : Spc F E n) (x : Fin n → E), x ≠ 0 →
    IsClosed (lineStab σ X x : Set (UAtSub σ X (evI F))) := by sorry
