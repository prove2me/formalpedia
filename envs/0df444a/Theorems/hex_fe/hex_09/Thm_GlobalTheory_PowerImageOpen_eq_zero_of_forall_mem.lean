-- Prove2me | Theorems.hex_fe.hex_09.Thm_GlobalTheory_PowerImageOpen_eq_zero_of_forall_mem
-- name    : GlobalTheory.PowerImageOpen.eq_zero_of_forall_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:20:16.249021+00:00
-- url     : https://prove2.me/theorems/fe09045c-8db9-4f2d-8f57-92bad8c483cd
-- title:
--   Power Image Open: eq zero of forall mem
-- statement:
--   The Power Image Open construction uses the eq zero of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfBounded.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfBounded.lean#L99-L108

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
omit [TopologicalSpace LL] [Algebra ℚ_[l] LL] [Fact l.Prime]

theorem GlobalTheory.PowerImageOpen.eq_zero_of_forall_mem [IsDomain O] [IsDiscreteValuationRing O] (hl : ¬ IsUnit (l : O))
    (o : O) (h : ∀ n, o ∈ Ideal.span {(l : O) ^ n}) : o = 0 := by sorry
