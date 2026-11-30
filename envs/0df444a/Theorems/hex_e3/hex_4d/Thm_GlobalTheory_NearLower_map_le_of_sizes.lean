-- Prove2me | Theorems.hex_e3.hex_4d.Thm_GlobalTheory_NearLower_map_le_of_sizes
-- name    : GlobalTheory.NearLower.map_le_of_sizes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:55:50.607817+00:00
-- url     : https://prove2.me/theorems/e34d9c82-dbe5-52c8-9879-7f133b557ddd
-- title:
--   Near Lower: map le of sizes
-- statement:
--   The Near Lower construction uses the map le of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSizeEqLeast.lean#L50-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSizeEqLeast.lean#L50-L124

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_18.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivarianceStatement
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.NearLower
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
  (X : InfinitePlace K → Matrix ι ι ℂ)

theorem GlobalTheory.NearLower.map_le_of_sizes (hX : ∀ v, IsUnit (X v).det) {L S A : Submodule (𝓞 K) V} (hL : L.FG)
    (hS : IsSat (Formalism.HermitianLatticesTheory.realize b X) L S) (hA : A ≤ L) (ψ : V →ₗ[K] V)
    (hψ : A.map (ψ.restrictScalars (𝓞 K)) ≤ L) {δ t : ℝ} (hδ : 0 < δ)
    (hn : ∀ v y, Formalism.HermitianLatticesTheory.normAt b X v (ψ y) ≤ δ * Formalism.HermitianLatticesTheory.normAt b X v y)
    (hAt : A ≠ ⊥ → largestSize b X A ≤ t)
    (hSt : ∀ N, S < N → N ≤ L → δ * t < sizeQ b X N S) :
    A.map (ψ.restrictScalars (𝓞 K)) ≤ S := by sorry
