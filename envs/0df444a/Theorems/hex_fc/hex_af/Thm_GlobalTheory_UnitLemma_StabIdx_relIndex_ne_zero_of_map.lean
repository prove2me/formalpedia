-- Prove2me | Theorems.hex_fc.hex_af.Thm_GlobalTheory_UnitLemma_StabIdx_relIndex_ne_zero_of_map
-- name    : GlobalTheory.UnitLemma.StabIdx.relIndex_ne_zero_of_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:15:56.70339+00:00
-- url     : https://prove2.me/theorems/fcaf1c83-bbaa-547d-8bbc-6dd66e4d274e
-- title:
--   Stab Idx: rel Index ne zero of map
-- statement:
--   The Stab Idx construction uses the rel Index ne zero of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StabilizerRelIndexIntUnitsNeZero.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StabilizerRelIndexIntUnitsNeZero.lean#L11-L20

import Mathlib
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_c7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeftStatement
import Definitions.hex_c6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralClosureFgFiniteEtaleDvrStatement
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.StabIdx

theorem GlobalTheory.UnitLemma.StabIdx.relIndex_ne_zero_of_map {G X : Type} [Group G] [Finite X] (H K : Subgroup G) (f : K → X)
    (hf : ∀ a b : K, f a = f b → (a : G)⁻¹ * b ∈ H) : H.relIndex K ≠ 0 := by sorry
