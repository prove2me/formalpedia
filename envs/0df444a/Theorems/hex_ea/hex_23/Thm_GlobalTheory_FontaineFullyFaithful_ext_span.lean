-- Prove2me | Theorems.hex_ea.hex_23.Thm_GlobalTheory_FontaineFullyFaithful_ext_span
-- name    : GlobalTheory.FontaineFullyFaithful.ext_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:29:33.847467+00:00
-- url     : https://prove2.me/theorems/ea230f3e-6969-507e-8f14-1ac0460ce454
-- title:
--   Fontaine Fully Faithful: ext span
-- statement:
--   The Fontaine Fully Faithful construction uses the ext span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L19-L28

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.FontaineFullyFaithful

theorem GlobalTheory.FontaineFullyFaithful.ext_span {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {O : Type} [CommRing O] [Module O M] [Module O N] {ι : Type} (v : ι → M)
    (hv : Submodule.span R (Set.range v) = ⊤) (P Q : M →ₗ[O] N) (hP : ∀ (r : R) y, P (r • y) = r • P y)
    (hQ : ∀ (r : R) y, Q (r • y) = r • Q y) (h : ∀ i, P (v i) = Q (v i)) (y : M) : P y = Q y := by sorry
