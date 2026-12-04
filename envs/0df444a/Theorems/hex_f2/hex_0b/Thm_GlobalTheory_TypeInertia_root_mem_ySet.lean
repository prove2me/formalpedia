-- Prove2me | Theorems.hex_f2.hex_0b.Thm_GlobalTheory_TypeInertia_root_mem_ySet
-- name    : GlobalTheory.TypeInertia.root_mem_ySet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:11:06.143576+00:00
-- url     : https://prove2.me/theorems/f20b1ea7-8cbd-55a2-bf40-4f94a28745d1
-- title:
--   Type Inertia: root mem y Set
-- statement:
--   The Type Inertia construction uses the root mem y Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L181-L191

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.TypeInertia.root_mem_ySet {S : (ZMod g)[X]} (hS : S ≠ 0) {c u : (ZMod g)ˣ} (hu : u = c ∨ u = c⁻¹) (t : ℕ)
    {y : Formalism.CyclotomicNorms.Fbar g} (hy : y ∈ Formalism.CyclotomicNorms.rootsBar (S * (X - C (u : ZMod g)) ^ t)) : y ∈ ySet S c := by sorry
