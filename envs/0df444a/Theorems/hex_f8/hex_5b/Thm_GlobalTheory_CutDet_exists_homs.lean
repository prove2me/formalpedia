-- Prove2me | Theorems.hex_f8.hex_5b.Thm_GlobalTheory_CutDet_exists_homs
-- name    : GlobalTheory.CutDet.exists_homs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:14.122131+00:00
-- url     : https://prove2.me/theorems/f85bf25d-4ced-53f5-b20b-767a245cd65e
-- title:
--   Cut Det: exists homs
-- statement:
--   The Cut Det construction uses the exists homs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L196-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L196-L250

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem GlobalTheory.CutDet.exists_homs (hinj : Function.Injective (algebraMap O K)) {X ι ρ τ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype τ] [DecidableEq τ]
    (A : Subalgebra O (X → Matrix ι ι O)) (π : X)
    (P : Matrix (ρ ⊕ τ) ι K) (Q : Matrix ι (ρ ⊕ τ) K) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (ψρ : (X → Matrix ι ι O) → Matrix ρ ρ O) (ψχ : τ → (X → Matrix ι ι O) → O)
    (h : ∀ a ∈ A, P * (a π).map (algebraMap O K) * Q = Matrix.fromBlocks ((ψρ a).map (algebraMap O K)) 0 0
      (Matrix.diagonal fun j => algebraMap O K (ψχ j a))) :
    (∃ f : A →ₐ[O] Matrix ρ ρ O, ∀ a, f a = ψρ a) ∧ ∀ j, ∃ f : A →ₐ[O] O, ∀ a, f a = ψχ j a := by sorry
