-- Prove2me | Theorems.hex_ff.hex_ba.Thm_GlobalTheory_EtC_Tens_res_apply
-- name    : GlobalTheory.EtC.Tens.res_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:06.090385+00:00
-- url     : https://prove2.me/theorems/ffba8b81-09f1-5d46-bdfd-6484edcc6114
-- title:
--   Tens: res apply
-- statement:
--   The Tens construction uses the res apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcyclicTensorAcyclicFlatEtaleComplex.lean#L249-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcyclicTensorAcyclicFlatEtaleComplex.lean#L249-L250

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
open scoped DirectSum TensorProduct

theorem GlobalTheory.EtC.Tens.res_apply {I J : Cx R} {V U : Scheme.{0}} (g : V ⟶ U) (w : ℤ) (x : Tens I J U w) (p) :
    Tens.res g w x p = TensorProduct.map ((I.X p.1.1).obj.map g.op).hom ((J.X p.1.2).obj.map g.op).hom (x p) := by sorry
