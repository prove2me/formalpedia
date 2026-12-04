-- Prove2me | Theorems.hex_e9.hex_bd.Thm_GlobalTheory_EtC_GmStep_LevelZero_cechC_pull_bijective
-- name    : GlobalTheory.EtC.GmStep.LevelZero.cechC_pull_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:34:58.0093+00:00
-- url     : https://prove2.me/theorems/e9bdae79-ce77-5446-9c45-bbe7f5a939bc
-- title:
--   Level Zero: cech C pull bijective
-- statement:
--   The Level Zero construction uses the cech C pull bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNervePullbackBijectiveDegreeZero.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNervePullbackBijectiveDegreeZero.lean#L18-L44

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_ba.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCechNerveLevelSpecTensorPowerStatement
import Definitions.hex_30.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselianStatement
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCechNervePullbackBijectiveDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.LevelZero
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.GmStep.LevelZero.cechC_pull_bijective : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) →
    ∀ (A' : Type) [CommRing A'] [Algebra A A'], Module.Finite A A' → ∀ (k : ℕ) (i : ℤ),
    Function.Bijective (pull _ (disc.map ((cechC A A').app (op ⦋k⦌))) (tw q i) 0) := by sorry
