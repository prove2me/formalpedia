-- Prove2me | Theorems.hex_e5.hex_60.Thm_GlobalTheory_Decompl_near_split
-- name    : GlobalTheory.Decompl.near_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:53.95106+00:00
-- url     : https://prove2.me/theorems/e5604399-c718-5ea9-8df7-6be7cf60485d
-- title:
--   Decompl: near split
-- statement:
--   The Decompl construction uses the near split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPiPowEllOfNearPi.lean#L87-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPiPowEllOfNearPi.lean#L87-L107

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPiPowEllOfNearPi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl
variable {O A R : Type} [CommRing O] [CommRing A] [CommRing R] [Algebra O R] {n : ℕ}

theorem GlobalTheory.Decompl.near_split [NeZero n] {ι : A →+* R} {p : ℕ} {t : R} (j : LetA O n →ₐ[O] R)
    (hj : ∀ a, ∃ b, j a = ι b) (ht : j letπ = t) (hu : IsUnit t)
    (φ₀ : PowerSeries O →ₐ[O] PowerSeries O) (φR : R → R)
    (hφj : ∀ b, φR (j b) = j (letφ φ₀ b))
    (hφ : ∀ x, Near ι p t 1 x → Near ι p t 1 (φR x))
    (hO : ∀ o : O, Near ι p t 1 (algebraMap O R o) → ∃ o' : O, o = (p : O) * o')
    (m : ℕ) (a : LetA O n) (ha : Near ι p t m (j a)) :
    ∃ a1 a2 : LetA O n, a = letπ ^ m * a1 + (p : LetA O n) * a2 := by sorry
