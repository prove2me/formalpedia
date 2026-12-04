-- Prove2me | Theorems.hex_ed.hex_67.Thm_GlobalTheory_RatGen_preconnected_infAdele
-- name    : GlobalTheory.RatGen.preconnected_infAdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:43.131813+00:00
-- url     : https://prove2.me/theorems/ed67baff-dc6a-50e7-ab56-0574b0b670e1
-- title:
--   Rat Gen: preconnected inf Adele
-- statement:
--   The Rat Gen construction uses the preconnected inf Adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L138-L145

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.RatGen.preconnected_infAdele (F : Type) [Field F] [NumberField F] : PreconnectedSpace (Ainf F) := by sorry
