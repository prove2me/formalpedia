-- Prove2me | Theorems.hex_f5.hex_b5.Thm_GlobalTheory_EtC_GenLC_isMul_add
-- name    : GlobalTheory.EtC.GenLC.isMul_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:41:21.707299+00:00
-- url     : https://prove2.me/theorems/f5b5be1c-ec93-5603-a674-ca56581acd56
-- title:
--   Gen LC: is Mul add
-- statement:
--   The Gen LC construction uses the is Mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeRankOneEtaleSheafEquivLocallyConstant.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeRankOneEtaleSheafEquivLocallyConstant.lean#L90-L99

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSepGlueOfSurjectiveFamilyStatement
import Definitions.hex_63.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeRankOneEtaleSheafEquivLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GenLC
variable {R : Type} [CommRing R] {F : Shv R}

theorem GlobalTheory.EtC.GenLC.isMul_add {S U : Scheme.{0}} (s : U ⟶ S) (g : Sec F S) (φ ψ : LocallyConstant U R) (x y : Sec F U)
    (hx : IsMul s g φ x) (hy : IsMul s g ψ y) : IsMul s g (φ + ψ) (x + y) := by sorry
