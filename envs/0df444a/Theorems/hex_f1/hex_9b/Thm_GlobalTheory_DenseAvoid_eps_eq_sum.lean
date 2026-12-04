-- Prove2me | Theorems.hex_f1.hex_9b.Thm_GlobalTheory_DenseAvoid_eps_eq_sum
-- name    : GlobalTheory.DenseAvoid.eps_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:43.124319+00:00
-- url     : https://prove2.me/theorems/f19b3b14-9baf-5a80-9cb1-1129a677bc35
-- title:
--   Dense Avoid: eps eq sum
-- statement:
--   The Dense Avoid construction uses the eps eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalPointPolynomialIdempotentUnitValue.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalPointPolynomialIdempotentUnitValue.lean#L57-L68

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_d0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointPolynomialIdempotentUnitValue
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.DenseAvoid
open GlobalTheory.LocalGlobalChar
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DenseAvoid.eps_eq_sum (S : Finset (HeightOneSpectrum (𝓞 F))) :
    eps S = pairA F 1 0 + ∑ v ∈ S, pairA F 0 (ind {v}) := by sorry
