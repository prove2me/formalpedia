-- Prove2me | Theorems.hex_ff.hex_c6.Thm_GlobalTheory_CharValCompare_intAt_sum
-- name    : GlobalTheory.CharValCompare.intAt_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:52:15.225376+00:00
-- url     : https://prove2.me/theorems/ffc659e8-45cb-590d-8884-67cf724d7eed
-- title:
--   Char Val Compare: int At sum
-- statement:
--   The Char Val Compare construction uses the int At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StandardRankOneLatticeOfLocal.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StandardRankOneLatticeOfLocal.lean#L94-L96

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [StarRing E]

theorem GlobalTheory.CharValCompare.intAt_sum {P : HeightOneSpectrum (𝓞 E)} {ι : Type} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IntAt P (f i)) :
    IntAt P (∑ i ∈ s, f i) := by sorry
