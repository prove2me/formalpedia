-- Prove2me | Theorems.hex_dc.hex_0b.Thm_GlobalTheory_Poinc_dichRelLift
-- name    : GlobalTheory.Poinc.dichRelLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:03:13.370196+00:00
-- url     : https://prove2.me/theorems/dc0b92ae-ed7a-5971-8635-ad1d1489cb87
-- title:
--   Poinc: dich Rel Lift
-- statement:
--   The Poinc construction uses the dich Rel Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruentTupleUnimodularImageOrLarge.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruentTupleUnimodularImageOrLarge.lean#L69-L98

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_bf.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSqMulPowLeProdBilinFormLatticeBasisStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.dichRelLift {X₀ : Type} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀] {ι : Type} [Fintype ι]
    (a : ι → X₀) (ha : Submodule.span ℤ (Set.range a) = ⊤) :
    ∃ S : Finset (ι → ℤ), (∀ c ∈ S, ∑ i, c i • a i = 0) ∧ ∀ (X : Type) [AddCommGroup X] (μ : ι → X),
      (∀ c ∈ S, ∑ i, c i • μ i = 0) → ∃ g : X₀ →ₗ[ℤ] X, ∀ i, g (a i) = μ i := by sorry
