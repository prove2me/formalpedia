-- Prove2me | Theorems.hex_f9.hex_ee.Thm_GroundTheory_Automorphic_MultiplicityOne_pair_lastVec_colShift
-- name    : GroundTheory.Automorphic.MultiplicityOne.pair_lastVec_colShift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:11.840241+00:00
-- url     : https://prove2.me/theorems/f9eeb5c2-f5dd-5f68-9b6d-59c497e3581b
-- title:
--   Multiplicity One: pair last Vec col Shift
-- statement:
--   The Multiplicity One construction uses the pair last Vec col Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L80-L86

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {n : ℕ} {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.MultiplicityOne.pair_lastVec_colShift {K : Type*} [Field K] [NumberField K] {k j : ℕ} (hkj : k < j)
    (x : Fin k → 𝔸[K]) (y : Fin j → 𝔸[K]) :
    pair (lastVec (K := K) j) (colShift hkj x y) = 0 := by sorry
