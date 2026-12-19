-- Prove2me | Theorems.hex_ea.hex_21.Thm_GlobalTheory_RecOne_zeta_derivation_cyc
-- name    : GlobalTheory.RecOne.zeta_derivation_cyc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:16:40.33124+00:00
-- url     : https://prove2.me/theorems/ea2112d9-0e9f-5df4-913b-bfdb4f02897b
-- title:
--   Rec One: zeta derivation cyc
-- statement:
--   The Rec One construction uses the zeta derivation cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsZetaDerivationInertiaCyclotomicAlgebra.lean#L154-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsZetaDerivationInertiaCyclotomicAlgebra.lean#L154-L210

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_0d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosure
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicDvdOfAevalPrimitiveRootInertiaFixedStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsZetaDerivationInertiaCyclotomicAlgebra
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
noncomputable section
open GlobalTheory GlobalTheory.RecOne
open ZetaDer Polynomial

theorem GlobalTheory.RecOne.zeta_derivation_cyc : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (A : ValuationSubring Ω), OverL l A → ∀ (N : ℕ) (z : A), IsPrimitiveRoot (z : Ω) (l ^ N) →
    ∃ D : A → FracA A, IsDerOn (cycAlg l A) D ∧
      D z = Submodule.Quotient.mk ((z : Ω) * (l : Ω) / (l : Ω) ^ N) := by sorry
