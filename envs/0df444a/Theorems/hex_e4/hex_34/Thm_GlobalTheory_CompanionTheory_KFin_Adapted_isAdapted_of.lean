-- Prove2me | Theorems.hex_e4.hex_34.Thm_GlobalTheory_CompanionTheory_KFin_Adapted_isAdapted_of
-- name    : GlobalTheory.CompanionTheory.KFin.Adapted.isAdapted_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:27:39.724028+00:00
-- url     : https://prove2.me/theorems/e4344ac1-d68f-55c2-8b38-27aa3c4fa773
-- title:
--   Adapted: is Adapted of
-- statement:
--   The Adapted construction uses the is Adapted of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMaxEvenAdaptedLattice.lean#L159-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMaxEvenAdaptedLattice.lean#L159-L175

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_3f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Adapted
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R}
  {V : Type} [AddCommGroup V] [Module R V] {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Adapted.isAdapted_of {r : ℕ} {x y : Fin r → V} {L : Submodule 𝔬 V} (hE : IsEvenInt c 𝔬 h L)
    (hx : ∀ i, x i ∈ L) (hy : ∀ i, y i ∈ L) : IsAdapted 𝔬 h x y L := by sorry
