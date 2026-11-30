-- Prove2me | Theorems.hex_ea.hex_5d.Thm_GlobalTheory_EtC_FlatTens_tensP_map_of
-- name    : GlobalTheory.EtC.FlatTens.tensP_map_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:54.767408+00:00
-- url     : https://prove2.me/theorems/ea5dbcf4-0d1e-5fcf-9491-399b1f920de8
-- title:
--   Flat Tens: tens P map of
-- statement:
--   The Flat Tens construction uses the tens P map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L79-L84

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
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.FlatTens.tensP_map_of {ι : Type} [DecidableEq ι] (A B : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    {U V : Scheme.{0}ᵒᵖ} (g : U ⟶ V) (i : ι) (a : (A i).obj U) (b : (B i).obj U) :
    ((tensP A B).map g).hom (DirectSum.of (fun i => (A i).obj U ⊗[ULift.{1} R] (B i).obj U) i (a ⊗ₜ b)) =
      DirectSum.of (fun i => (A i).obj V ⊗[ULift.{1} R] (B i).obj V) i (((A i).map g).hom a ⊗ₜ ((B i).map g).hom b) := by sorry
