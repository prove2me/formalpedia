-- Prove2me | Theorems.hex_ef.hex_70.Thm_SheetDecomposition_conjFam_fund
-- name    : SheetDecomposition.conjFam_fund
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:23:22.080408+00:00
-- url     : https://prove2.me/theorems/ef707a97-577e-568f-b79f-b78e5354e34a
-- title:
--   Sheet Decomposition: conj Fam fund
-- statement:
--   The Sheet Decomposition construction uses the conj Fam fund property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean#L84-L95

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
  GlobalTheory.CompanionTheory.Ar.Cusp.ConjFam
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem SheetDecomposition.conjFam_fund {F : UnivFam E Ψ j j' n g Λ} {Γ : Subgroup (Λ ≃ₗ[𝓞 E] Λ)} {FF : Set (Fin n → ℂ)}
    (h : F.IsFundSet Γ FF) : (conjFam F).IsFundSet Γ (star ⁻¹' FF) := by sorry
