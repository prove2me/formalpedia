-- Prove2me | Theorems.hex_ff.hex_59.Thm_GlobalTheory_PlaceBridge_mem_GK_iff
-- name    : GlobalTheory.PlaceBridge.mem_GK_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:25:26.39618+00:00
-- url     : https://prove2.me/theorems/ff5949e2-ba29-44f5-a9ba-414f4d728c24
-- title:
--   Place Bridge: mem GK iff
-- statement:
--   The Place Bridge construction uses the mem GK iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L213-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L213-L226

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {j : Ω →+* PadicAlgCl l}
omit [NumberField E] [IsAlgClosure E Ω]

theorem GlobalTheory.PlaceBridge.mem_GK_iff (K : Loc.FinExt l)
    (hK : K.1 = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x)))
    (τ : Loc.GQ l) : τ ∈ Loc.GK K ↔ ∀ x : E, τ (j (algebraMap E Ω x)) = j (algebraMap E Ω x) := by sorry
