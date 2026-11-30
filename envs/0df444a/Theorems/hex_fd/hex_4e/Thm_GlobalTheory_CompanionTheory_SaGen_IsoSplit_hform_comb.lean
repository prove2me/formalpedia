-- Prove2me | Theorems.hex_fd.hex_4e.Thm_GlobalTheory_CompanionTheory_SaGen_IsoSplit_hform_comb
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoSplit.hform_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:15:46.347551+00:00
-- url     : https://prove2.me/theorems/fd4ec39f-6646-5d41-85b1-6c5ff9236d69
-- title:
--   Iso Split: hform comb
-- statement:
--   The Iso Split construction uses the hform comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicOfSplitIdempotent.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicOfSplitIdempotent.lean#L12-L20

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_65.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotent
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoSplit

theorem GlobalTheory.CompanionTheory.SaGen.IsoSplit.hform_comb {R : Type} [CommRing R] {n : Type} [Fintype n] (c : R →+* R) (Jm : Matrix n n R)
    (a b a' b' : n → R) (s t p q : R) :
    Formalism.UG.hform c Jm (s • a + t • b) (p • a' + q • b') =
      c s * p * Formalism.UG.hform c Jm a a' + c s * q * Formalism.UG.hform c Jm a b' +
        c t * p * Formalism.UG.hform c Jm b a' + c t * q * Formalism.UG.hform c Jm b b' := by sorry
