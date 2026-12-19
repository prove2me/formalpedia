-- Prove2me | Theorems.hex_fe.hex_bd.Thm_GlobalTheory_RecOne_CycRoots_approxRoot_fix_ineCyc
-- name    : GlobalTheory.RecOne.CycRoots.approxRoot_fix_ineCyc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:44:23.394225+00:00
-- url     : https://prove2.me/theorems/febd474c-026a-5234-bc7e-8e4f3bfd2cc6
-- title:
--   Cyc Roots: approx Root fix ine Cyc
-- statement:
--   The Cyc Roots construction uses the approx Root fix ine Cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxRootFixedFieldInertiaCyclotomicKernel.lean#L40-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxRootFixedFieldInertiaCyclotomicKernel.lean#L40-L116

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_8d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationZetaSubOnePowTotient
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedElementLthPowerModStatement
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemInertiaInvariantsCyclotomicAlgebraIffStatement
import Definitions.hex_81.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxRootFixedFieldInertiaCyclotomicKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
open GlobalTheory GlobalTheory.RecOne GlobalTheory.RecOne.CycRoots

theorem GlobalTheory.RecOne.CycRoots.approxRoot_fix_ineCyc : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ x ∈ A) →
    0 < v (l : Ω) → v (l : Ω) < 1 → ApproxRoot l v (Fix Ω (ineCyc l A)) := by sorry
