-- Prove2me | Theorems.hex_dc.hex_55.Thm_GlobalTheory_Ord2_noab_norm_two
-- name    : GlobalTheory.Ord2.noab_norm_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:36:15.118142+00:00
-- url     : https://prove2.me/theorems/dc550961-cc4a-5815-a546-c9bdd8c2529b
-- title:
--   Ord2: noab norm two
-- statement:
--   The Ord2 construction uses the noab norm two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L27-L35

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Definitions.hex_03.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvariance
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrreduStatement
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisHomZlLipschitzOfKerLeLinearGroupStatement
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomPadicIntTrivialOfIrreducibleCompactRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
open GlobalTheory.SmallMat

theorem GlobalTheory.Ord2.noab_norm_two (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Qbar l)‖ ≤ ‖(2 : Qbar l)‖ := by sorry
