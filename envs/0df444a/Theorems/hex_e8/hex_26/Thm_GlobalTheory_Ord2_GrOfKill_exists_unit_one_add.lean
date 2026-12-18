-- Prove2me | Theorems.hex_e8.hex_26.Thm_GlobalTheory_Ord2_GrOfKill_exists_unit_one_add
-- name    : GlobalTheory.Ord2.GrOfKill.exists_unit_one_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T09:58:52.159472+00:00
-- url     : https://prove2.me/theorems/e826d970-7cad-561f-b67a-362d4f084458
-- title:
--   Gr Of Kill: exists unit one add
-- statement:
--   The Gr Of Kill construction uses the exists unit one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GreenbergOrdinaryOfVanishingOnCycloKernel.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GreenbergOrdinaryOfVanishingOnCycloKernel.lean#L12-L18

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_2f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergOrdinaryOfVanishingOnCycloKernel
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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GrOfKill

theorem GlobalTheory.Ord2.GrOfKill.exists_unit_one_add (l : ℕ) [Fact l.Prime] : ∃ u : ℤ_[l]ˣ, (u : ℤ_[l]) = ((1 + l : ℕ) : ℤ_[l]) := by sorry
