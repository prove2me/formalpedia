-- Prove2me | Theorems.hex_fe.hex_78.Thm_GlobalTheory_Cut_PolyInertia_aeval_map_eq_sum
-- name    : GlobalTheory.Cut.PolyInertia.aeval_map_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:28:02.05706+00:00
-- url     : https://prove2.me/theorems/fe78e00c-b0e0-5865-8fd3-a747ffcf3d9a
-- title:
--   Poly Inertia: aeval map eq sum
-- statement:
--   The Poly Inertia construction uses the aeval map eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCocyclesCharBlockOtherTypePrime.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCocyclesCharBlockOtherTypePrime.lean#L19-L24

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_d5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharUnramifiedAwayFromEllStatement
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.PolyInertia

theorem GlobalTheory.Cut.PolyInertia.aeval_map_eq_sum {T O A : Type} [CommRing T] [CommRing O] [Ring A] [Algebra O A]
    (f : T →+* O) (P : Polynomial T) (a : A) :
    Polynomial.aeval a (P.map f) = ∑ k : Fin (P.natDegree + 1), f (P.coeff k) • a ^ (k : ℕ) := by sorry
