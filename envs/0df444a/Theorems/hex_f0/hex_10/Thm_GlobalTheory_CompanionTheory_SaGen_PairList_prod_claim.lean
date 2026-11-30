-- Prove2me | Theorems.hex_f0.hex_10.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_prod_claim
-- name    : GlobalTheory.CompanionTheory.SaGen.PairList.prod_claim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:28:50.608748+00:00
-- url     : https://prove2.me/theorems/f010d748-6380-57ad-a84c-3ec04d5489ab
-- title:
--   Pair List: prod claim
-- statement:
--   The Pair List construction uses the prod claim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L157-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L157-L203

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}

theorem GlobalTheory.CompanionTheory.SaGen.PairList.prod_claim (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) (a₀ : Fin M → R) (n' : R)
    (hn' : n' * Formalism.UG.hform c Jm a₀ a₀ = 1) (H : Subgroup (GL (Fin M) R))
    (hH : ∀ y ∈ Formalism.UG.UJ c Jm, IsQPair c Jm (y : Matrix (Fin M) (Fin M) R) → y ∈ H)
    (l : List (GL (Fin M) R))
    (hl : ∀ y ∈ l, y ∈ Formalism.UG.UJ c Jm ∧ IsQR c Jm (y : Matrix (Fin M) (Fin M) R)) :
    ∃ h ∈ H, (h : Matrix (Fin M) (Fin M) R).det = 1 ∧ ∃ μ : R, μ * c μ = 1 ∧
      ∃ g ∈ Formalism.UG.UJ c Jm, (g : Matrix (Fin M) (Fin M) R) = qr c Jm a₀ ((μ - 1) * n') ∧ l.prod = h * g := by sorry
