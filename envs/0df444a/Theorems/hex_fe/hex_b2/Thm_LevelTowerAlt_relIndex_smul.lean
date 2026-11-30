-- Prove2me | Theorems.hex_fe.hex_b2.Thm_LevelTowerAlt_relIndex_smul
-- name    : LevelTowerAlt.relIndex_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:16.859306+00:00
-- url     : https://prove2.me/theorems/feb28440-d9a6-4990-94bc-06acd4900010
-- title:
--   Level Tower Alt: rel Index smul
-- statement:
--   The Level Tower Alt construction uses the rel Index smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L108-L142

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]

theorem LevelTowerAlt.relIndex_smul {n : ℕ} {b : Fin n → V} (hb : LinearIndependent L b) (𝔞 : Ideal (𝓞 L)) (h𝔞 : 𝔞 ≠ ⊥)
    {M : Submodule (𝓞 L) V} (h1 : Sub M (Submodule.span (𝓞 L) (Set.range b)))
    (h2 : Sub (Submodule.span (𝓞 L) (Set.range b)) M) :
    (𝔞 • M).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 ∧
      (𝔞 • M).toAddSubgroup.relIndex M.toAddSubgroup ≤ Ideal.absNorm 𝔞 ^ n := by sorry
