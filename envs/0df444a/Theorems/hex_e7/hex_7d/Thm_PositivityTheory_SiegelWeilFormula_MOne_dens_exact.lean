-- Prove2me | Theorems.hex_e7.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_MOne_dens_exact
-- name    : PositivityTheory.SiegelWeilFormula.MOne.dens_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:39:46.467615+00:00
-- url     : https://prove2.me/theorems/e77dd22a-b105-58d0-88d3-67db77669174
-- title:
--   MOne: dens exact
-- statement:
--   The MOne construction uses the dens exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/MassOneCounts/DensExact.lean#L20-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/MassOneCounts/DensExact.lean#L20-L171

import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_aa.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasureStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_c7.hex_33.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_MassOneCounts_DensExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.MOne
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.CompanionTheory.SW.LGPrim
open scoped TensorProduct ENNReal NNReal Matrix
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "𝓴" => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers F v)
local notation "res" => IsLocalRing.residue (HeightOneSpectrum.adicCompletionIntegers F v)

theorem PositivityTheory.SiegelWeilFormula.MOne.dens_exact (lam : Measure (Fv F v)) (hlam : IsStdV v lam) (h2 : Valued.v (2 : Fv F v) = 1)
    (ι : Type) [Fintype ι] [DecidableEq ι] (BO : Matrix ι ι 𝒪) (hBs : (BO.map phi).IsSymm)
    (hBdet : Valued.v (BO.map phi).det = 1) (s : 𝒪) (hsu : Valued.v (s : Fv F v) = 1)
    (A : Set (Fv F v)) (hA : MeasurableSet A) (hAs : A ⊆ {z | Valued.v (z - s) < Valued.v (s : Fv F v)}) :
    (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
        (2 : Fv F v)⁻¹ * (x ⬝ᵥ ((BO.map phi) *ᵥ x)) ∈ A} =
      ((Nat.card {y : ι → 𝓴 // (2 : 𝓴)⁻¹ * (y ⬝ᵥ ((BO.map res) *ᵥ y)) = res s} : ℝ≥0∞) *
        (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹ ^ (Fintype.card ι - 1)) * lam A := by sorry
