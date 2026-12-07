-- Prove2me | Theorems.hex_f4.hex_d3.Thm_P2M_GlobalTheory_RatCoord_incM_smul__ca8d4175ccab
-- name    : P2M_GlobalTheory_RatCoord_incM_smul__ca8d4175ccab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:31:20.521713+00:00
-- url     : https://prove2.me/theorems/f4d35015-6954-56b3-90ff-78b9582c2178
-- title:
--   P2 M Global Theory Rat Coord inc M smul  ca8d4175ccab: P2 M Global Theory Rat Coord inc M smul  ca8d4175ccab
-- statement:
--   The P2 M Global Theory Rat Coord inc M smul  ca8d4175ccab construction uses the P2 M Global Theory Rat Coord inc M smul  ca8d4175ccab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticModelRationalCoordinates.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticModelRationalCoordinates.lean#L38-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticModelRationalCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.RatCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_RatCoord_incM_smul__ca8d4175ccab {m k : Type} (c : F) (x : Matrix m k E) :
    incM F (c • x) = algebraMap F (AF F) c • incM F x := by sorry

alias «GlobalTheory».«RatCoord».«incM_smul'» := P2M_GlobalTheory_RatCoord_incM_smul__ca8d4175ccab
