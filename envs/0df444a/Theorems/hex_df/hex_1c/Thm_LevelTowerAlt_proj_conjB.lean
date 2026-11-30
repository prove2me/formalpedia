-- Prove2me | Theorems.hex_df.hex_1c.Thm_LevelTowerAlt_proj_conjB
-- name    : LevelTowerAlt.proj_conjB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:28:51.387675+00:00
-- url     : https://prove2.me/theorems/df1cdbcc-4f92-4543-8fc7-39fc7d27f4e6
-- title:
--   Level Tower Alt: proj conj B
-- statement:
--   The Level Tower Alt construction uses the proj conj B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeConjugateCusp.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeConjugateCusp.lean#L104-L109

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_a5.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeConjugateCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ]
omit [IsCMField E]

theorem LevelTowerAlt.proj_conjB (ρ : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)) (s : 𝓞 E →+* ℂ) (x : Fin g → ℂ) :
    proj (conjB ρ) ((starRingEnd ℂ).comp s) (star x) = star (proj ρ s x) := by sorry
