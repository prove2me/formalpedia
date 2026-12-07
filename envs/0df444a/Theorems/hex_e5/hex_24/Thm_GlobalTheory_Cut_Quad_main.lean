-- Prove2me | Theorems.hex_e5.hex_24.Thm_GlobalTheory_Cut_Quad_main
-- name    : GlobalTheory.Cut.Quad.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:40:03.98032+00:00
-- url     : https://prove2.me/theorems/e524646f-8094-5ec7-9fc6-cfb169efe327
-- title:
--   Quad: main
-- statement:
--   The Quad construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthInertiaRestrictionCocyclesLe.lean#L90-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthInertiaRestrictionCocyclesLe.lean#L90-L125

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpanRhoCharLeCocyclesStatement
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstantStatement
import Definitions.hex_d5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharUnramifiedAwayFromEllStatement
import Definitions.hex_b2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLe
import Theorems.hex_54.hex_05.Thm_GlobalTheory_Cut_Coc_main
import Theorems.hex_8d.hex_1b.Thm_GlobalTheory_CycUnram_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Quad

theorem GlobalTheory.Cut.Quad.main : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → GoodCongruenceObjects D.nd r ρ π S → π ∈ Xs → ∀ v, v ∈ D.nd.S i ∨ v ∈ D.nd.Q i → QuadAt i r Xs v → ∀ c : Fin D.R.t, Module.length (D.nd.O i) ↥(resIne i (cocChi i r S Xs c) v) ≤ lenQ i (D.nd.zeta i v - 1) := by sorry
