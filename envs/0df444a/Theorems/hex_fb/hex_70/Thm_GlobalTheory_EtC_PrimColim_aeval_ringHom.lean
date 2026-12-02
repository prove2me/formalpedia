-- Prove2me | Theorems.hex_fb.hex_70.Thm_GlobalTheory_EtC_PrimColim_aeval_ringHom
-- name    : GlobalTheory.EtC.PrimColim.aeval_ringHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:24:55.764581+00:00
-- url     : https://prove2.me/theorems/fb70cd0c-0e5f-5b38-9dc3-41dd2074140f
-- title:
--   Prim Colim: aeval ring Hom
-- statement:
--   The Prim Colim construction uses the aeval ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicPrimitiveRootsFilteredColimit.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicPrimitiveRootsFilteredColimit.lean#L30-L32

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclotomicPrimitiveRootsFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimColim
variable {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}

theorem GlobalTheory.EtC.PrimColim.aeval_ringHom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (p : Polynomial ℤ) :
    Polynomial.aeval (φ a) p = φ (Polynomial.aeval a p) := by sorry
