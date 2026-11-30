-- Prove2me | Theorems.hex_fa.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_DualPair_dualRevTri
-- name    : GlobalTheory.CompanionTheory.Ar.DualPair.dualRevTri
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:43.096605+00:00
-- url     : https://prove2.me/theorems/fa83acc9-0b35-56d5-93a0-1556c1285988
-- title:
--   Dual Pair: dual Rev Tri
-- statement:
--   The Dual Pair construction uses the dual Rev Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReversedDualTriangular.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReversedDualTriangular.lean#L10-L15

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_25.hex_1b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DualBasisReverseTriangular
import Definitions.hex_08.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReversedDualTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.DualPair

theorem GlobalTheory.CompanionTheory.Ar.DualPair.dualRevTri : ∀ (Ω : Type) [Field Ω] (r : ℕ) (w w' v v' : Module.Basis (Fin r) Ω (Fin r → Ω)),
    (∀ i j, w i ⬝ᵥ v j = if i = j.rev then 1 else 0) → (∀ i j, w' i ⬝ᵥ v' j = if i = j.rev then 1 else 0) →
    (∀ i j, i < j → w.repr (w' i) j = 0) →
    (∀ i j, i < j → v.repr (v' i) j = 0) ∧ ∀ i, v.repr (v' i) i * w.repr (w' i.rev) i.rev = 1 := by sorry
