-- Prove2me | Theorems.hex_f6.hex_bc.Thm_GlobalTheory_Mass_RowMean_glue_spec
-- name    : GlobalTheory.Mass.RowMean.glue_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:58:22.009189+00:00
-- url     : https://prove2.me/theorems/f6bc8c06-4723-5cc1-83f5-1b794c91c56d
-- title:
--   Row Mean: glue spec
-- statement:
--   The Row Mean construction uses the glue spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbSumFibreEquiv.lean#L326-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbSumFibreEquiv.lean#L326-L447

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {T : ℕ} (hT : T.Prime) {z : V} {U : Submodule K V}
  (hz : h z z = -(T : K)) (hU : ∀ v, v ∈ U ↔ h z v = 0)
variable {M : Submodule (𝓞 K) U} (hM : IsIntLat (hRes h U) M) {x : U} (hx : x ∈ dual (hRes h U) M)
  (g1 : ∀ y ∈ dual (hRes h U) M, ∃ r : 𝓞 K, y - r • x ∈ M)
  (g2 : ∀ r : 𝓞 K, r • x ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)})
  {c : 𝓞 K} (hc : algebraMap (𝓞 K) K c = T * hRes h U x x)
  (hc' : ∀ r : 𝓞 K, r * c ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)})
omit [FiniteDimensional K V]
include hs hT hz hU hM hx g1 g2 hc hc'

theorem GlobalTheory.Mass.RowMean.glue_spec (b : 𝓞 K) (hb : b * cj b - c ∈ Ideal.span {(T : 𝓞 K)}) :
    Submodule.IsLattice K (glue U M x z (algebraMap (𝓞 K) K b / T)) ∧
    IsUnimodular h (glue U M x z (algebraMap (𝓞 K) K b / T)) ∧
    (∀ t : K, t • z ∈ glue U M x z (algebraMap (𝓞 K) K b / T) ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧
    latIn U (glue U M x z (algebraMap (𝓞 K) K b / T)) = M := by sorry
