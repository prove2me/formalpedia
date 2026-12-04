-- Prove2me | Theorems.hex_e2.hex_e8.Thm_GlobalTheory_DivTransport_mul_eq_iff
-- name    : GlobalTheory.DivTransport.mul_eq_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:42:39.058212+00:00
-- url     : https://prove2.me/theorems/e2e8d333-a3c0-52c1-9c63-54074ad0b51e
-- title:
--   Div Transport: mul eq iff
-- statement:
--   The Div Transport construction uses the mul eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L33-L40

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.DivTransport.mul_eq_iff {n : Type} {v : HeightOneSpectrum (𝓞 F)} {ε : Af F ⊗[F] E}
    (hε : ∀ w, w ≠ v → evF E w ε = 0) (x x' : n → Af F ⊗[F] E) :
    ((fun a => ε * x a) = fun a => ε * x' a) ↔ evF E v ε • evVec v x = evF E v ε • evVec v x' := by sorry
