-- Prove2me | Theorems.hex_e6.hex_7a.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_near_unit
-- name    : GlobalTheory.CompanionTheory.SaGen.NearPair.near_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:15:55.144868+00:00
-- url     : https://prove2.me/theorems/e67a0b45-4243-5079-806b-fc7da77dc790
-- title:
--   Near Pair: near unit
-- statement:
--   The Near Pair construction uses the near unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L215-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L215-L242

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {M : ℕ}

theorem GlobalTheory.CompanionTheory.SaGen.NearPair.near_unit {P : Type} [TopologicalSpace P] (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
    (x : Formalism.UG.UJ c Jm) (V : Set (Formalism.UG.UJ c Jm)) (hV : V ∈ 𝓝 x) (X Y : P → Matrix (Fin M) (Fin M) R) (p₀ : P)
    (hXC : ContinuousAt X p₀) (hYC : ContinuousAt Y p₀)
    (hX0 : X p₀ = ((x.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R)) (hXY0 : X p₀ * Y p₀ = 1)
    (hfac : ∀ᶠ p in 𝓝 p₀, X p * Y p = 1 ∧ Y p * X p = 1 ∧ Formalism.UG.cT c (X p) * Jm * X p = Jm) :
    ∀ᶠ p in 𝓝 p₀, ∃ x' ∈ V, ((x'.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) = X p := by sorry
