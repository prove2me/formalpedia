-- Prove2me | Theorems.hex_e2.hex_c8.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_exists_diag
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoOpen.exists_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:05.223594+00:00
-- url     : https://prove2.me/theorems/e2c81c39-4747-5189-9bec-d488f5e73231
-- title:
--   Iso Open: exists diag
-- statement:
--   The Iso Open construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L40-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L40-L65

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
variable {c Jm}

theorem GlobalTheory.CompanionTheory.SaGen.IsoOpen.exists_diag (hc : ∀ t, c (c t) = t) (hJ : ∀ i j, c (Jm j i) = Jm i j) (i2 : R) (h2 : i2 * 2 = 1)
    (hi2 : c i2 = i2) (u v : Fin M → R) (huu : Formalism.UG.hform c Jm u u = 0) (huv : Formalism.UG.hform c Jm u v = 1) :
    ∃ a b : Fin M → R, Formalism.UG.hform c Jm a a = 2 ∧ Formalism.UG.hform c Jm b b = -2 ∧
      Formalism.UG.hform c Jm a b = 0 ∧ Formalism.UG.hform c Jm b a = 0 := by sorry
