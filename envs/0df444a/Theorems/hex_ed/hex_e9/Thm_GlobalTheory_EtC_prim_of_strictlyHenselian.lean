-- Prove2me | Theorems.hex_ed.hex_e9.Thm_GlobalTheory_EtC_prim_of_strictlyHenselian
-- name    : GlobalTheory.EtC.prim_of_strictlyHenselian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:46:27.72923+00:00
-- url     : https://prove2.me/theorems/ede99ca1-9745-5234-9245-0649905b5a1f
-- title:
--   Et C: prim of strictly Henselian
-- statement:
--   The Et C construction uses the prim of strictly Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyCyclotomicPrimitiveRootsOfStrictlyHensel.lean#L9-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyCyclotomicPrimitiveRootsOfStrictlyHensel.lean#L9-L36

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_d3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCyclotomicPrimitiveRootsOfStrictlyHensel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open Polynomial

theorem GlobalTheory.EtC.prim_of_strictlyHenselian : ∀ (q : ℕ) (A : Type) [CommRing A], SH A → IsUnit (q : A) → Nonempty (Prim q A) := by sorry
