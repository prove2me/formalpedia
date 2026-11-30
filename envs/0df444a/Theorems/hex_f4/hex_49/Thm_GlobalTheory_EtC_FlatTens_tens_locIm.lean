-- Prove2me | Theorems.hex_f4.hex_49.Thm_GlobalTheory_EtC_FlatTens_tens_locIm
-- name    : GlobalTheory.EtC.FlatTens.tens_locIm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:53.316973+00:00
-- url     : https://prove2.me/theorems/f4490b1e-7446-53e1-88ab-6ae9af66a9a3
-- title:
--   Flat Tens: tens loc Im
-- statement:
--   The Flat Tens construction uses the tens loc Im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L296-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L296-L315

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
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
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.FlatTens.tens_locIm {ι : Type} {A B M N : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : ∀ i, A i ⟶ M i)
    (g : ∀ i, B i ⟶ N i)
    (hfs : ∀ i (U : Scheme.{0}) (y : (M i).obj (op U)), Loc U fun V k => ∃ x, ((f i).app (op V)).hom x = ((M i).map k.op).hom y)
    (hgs : ∀ i (U : Scheme.{0}) (y : (N i).obj (op U)), Loc U fun V k => ∃ x, ((g i).app (op V)).hom x = ((N i).map k.op).hom y)
    (U : Scheme.{0}) (x : (tensP M N).obj (op U)) : x ∈ locIm (tensMap f g) U := by sorry
