-- Prove2me | Theorems.hex_f4.hex_5e.Thm_GlobalTheory_AdmClasses_ClosedClass_level
-- name    : GlobalTheory.AdmClasses.ClosedClass.level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:19:05.486225+00:00
-- url     : https://prove2.me/theorems/f45e5a89-a1c8-4d56-be77-31de98069f83
-- title:
--   Closed Class: level
-- statement:
--   The Closed Class construction uses the level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L125-L132

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
variable {O G : Type} [CommRing O] [Group G]
variable {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}
variable [TopologicalSpace G]
variable {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  {π : Representation O G M} {π' : Representation O G M'}

theorem GlobalTheory.AdmClasses.ClosedClass.level (h : ClosedClass Ad) {lam : O} {a b : ℕ} (ha : ∀ m : M, lam ^ a • m = 0)
    (hb : ∀ m : M, lam ^ b • m = 0) (z : ↥(Z1 π ⊤)) (h1 : Ad _ π)
    (h2 : Ad _ (Representation.trivial O G (O ⧸ Ideal.span {lam ^ b})))
    (h3 : Ad _ (extRep π ha z)) : Ad _ (extRep π hb z) := by sorry
