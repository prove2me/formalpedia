-- Prove2me | Theorems.hex_f0.hex_7b.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_localise
-- name    : GlobalTheory.Mass.CyclicGenus.Cyc.localise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:47.140482+00:00
-- url     : https://prove2.me/theorems/f07b668f-9e4b-59b2-9b8c-30cfadb4bb43
-- title:
--   Cyc: localise
-- statement:
--   The Cyc construction uses the localise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CyclicDiscriminantLatticesFormOneGenus.lean#L74-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CyclicDiscriminantLatticesFormOneGenus.lean#L74-L101

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.CyclicGenus
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

theorem GlobalTheory.Mass.CyclicGenus.Cyc.localise {M' L' M : Submodule R W} {I P : Ideal R} (h : Cyc M' L' I) (hP : P.IsMaximal)
    (S : Submonoid R) (hS : ∀ s ∈ S, s ∉ P) (hIP : I ≤ P) (hPI : ∀ r ∈ P, ∃ t ∈ S, t * r ∈ I)
    (hM : locS S M' = locS S M) : Cyc M (M ⊓ locS S L') P := by sorry
