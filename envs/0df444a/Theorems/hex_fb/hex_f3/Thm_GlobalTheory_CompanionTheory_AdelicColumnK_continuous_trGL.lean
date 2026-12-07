-- Prove2me | Theorems.hex_fb.hex_f3.Thm_GlobalTheory_CompanionTheory_AdelicColumnK_continuous_trGL
-- name    : GlobalTheory.CompanionTheory.AdelicColumnK.continuous_trGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:51.407481+00:00
-- url     : https://prove2.me/theorems/fbf304a2-38b0-5eaf-a2a5-6d23874ff8b1
-- title:
--   Adelic Column K: continuous tr GL
-- statement:
--   The Adelic Column K construction uses the continuous tr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactColumnsNormLowerBound.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactColumnsNormLowerBound.lean#L17-L21

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_38.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicColumnK

theorem GlobalTheory.CompanionTheory.AdelicColumnK.continuous_trGL {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (trGL : GL (Fin n) R → GL (Fin n) R) := by sorry
