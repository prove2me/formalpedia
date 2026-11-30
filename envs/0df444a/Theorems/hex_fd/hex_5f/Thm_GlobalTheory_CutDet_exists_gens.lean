-- Prove2me | Theorems.hex_fd.hex_5f.Thm_GlobalTheory_CutDet_exists_gens
-- name    : GlobalTheory.CutDet.exists_gens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:14.563618+00:00
-- url     : https://prove2.me/theorems/fd5f2dec-175a-5411-9c6d-465dd3b80038
-- title:
--   Cut Det: exists gens
-- statement:
--   The Cut Det construction uses the exists gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L346-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L346-L363

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDet
variable {O X Γ M : Type} [CommRing O] [Ring M] [Algebra O M] [Monoid Γ]

theorem GlobalTheory.CutDet.exists_gens {B : Type} [Ring B] [Algebra O B] [IsNoetherian O B] (A : Subalgebra O B) (y : Γ → B) :
    ∃ (g : ℕ) (γ : Fin g → Γ), ∀ (m : ℕ) (a : Fin m → B) (s : Fin m → Γ), (∀ k, a k ∈ A) →
      ∃ θ : Fin g → A, ∑ k, a k * y (s k) = ∑ q, (θ q : B) * y (γ q) := by sorry
