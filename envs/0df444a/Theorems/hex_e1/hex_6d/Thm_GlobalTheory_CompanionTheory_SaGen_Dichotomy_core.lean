-- Prove2me | Theorems.hex_e1.hex_6d.Thm_GlobalTheory_CompanionTheory_SaGen_Dichotomy_core
-- name    : GlobalTheory.CompanionTheory.SaGen.Dichotomy.core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:15:28.492011+00:00
-- url     : https://prove2.me/theorems/e16df106-d3aa-5ec0-8407-f944c51389a9
-- title:
--   Dichotomy: core
-- statement:
--   The Dichotomy construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorFieldOrSplitIdempotent.lean#L15-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorFieldOrSplitIdempotent.lean#L15-L81

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Dichotomy
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem GlobalTheory.CompanionTheory.SaGen.Dichotomy.core (s : R →+* R) (T : R) (D : K) (hT : T * T = algebraMap K R D) (hD : D ≠ 0) (h2 : (2 : K) ≠ 0)
    (hsK : ∀ x, s (algebraMap K R x) = algebraMap K R x) (hsT : s T = -T)
    (hspan : ∀ z : R, ∃ x y : K, z = algebraMap K R x + algebraMap K R y * T)
    (hind : ∀ x y : K, algebraMap K R x + algebraMap K R y * T = 0 → x = 0 ∧ y = 0) :
    IsField R ∨ ∃ e : R, e * e = e ∧ e + s e = 1 ∧ e * s e = 0 := by sorry
