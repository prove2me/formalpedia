-- Prove2me | Theorems.hex_de.hex_2f.Thm_GlobalTheory_IsotOrth_orbit_finite
-- name    : GlobalTheory.IsotOrth.orbit_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:39:18.739787+00:00
-- url     : https://prove2.me/theorems/de2f61a2-af68-57b3-8179-00c778396c52
-- title:
--   Isot Orth: orbit finite
-- statement:
--   The Isot Orth construction uses the orbit finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L177-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L177-L201

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open ReciprocityTheory.Aut

theorem GlobalTheory.IsotOrth.orbit_finite {A : Type} [AddCommGroup A] [Module ℂ A] (ρ : GAf L n →* Module.End ℂ A) {N : ℕ} (hN : 0 < N)
    (y : A) (hy : ∀ κ, Cong L n N κ → ρ κ y = y) :
    ((fun k : GAf L n => ρ k y) '' (Umax L n : Set (GAf L n))).Finite := by sorry
