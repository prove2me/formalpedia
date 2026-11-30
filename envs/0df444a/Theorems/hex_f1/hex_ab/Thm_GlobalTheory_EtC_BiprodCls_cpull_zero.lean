-- Prove2me | Theorems.hex_f1.hex_ab.Thm_GlobalTheory_EtC_BiprodCls_cpull_zero
-- name    : GlobalTheory.EtC.BiprodCls.cpull_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:39.014588+00:00
-- url     : https://prove2.me/theorems/f1abdeb6-3362-5ef2-ab05-3d2b906a0888
-- title:
--   Biprod Cls: cpull zero
-- statement:
--   The Biprod Cls construction uses the cpull zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackBiprodInlInrBijective.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackBiprodInlInrBijective.lean#L40-L48

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.BiprodCls
variable {R : Type} [CommRing R]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.BiprodCls.cpull_zero {K L : _root_.GlobalTheory.EtC.Cx R}
    (I : _root_.GlobalTheory.EtC.Cx R) (n : ℤ) (x : CohomologyClass L I n) :
    _root_.GlobalTheory.EtC.cpull (0 : K ⟶ L) I n x = 0 := by sorry
