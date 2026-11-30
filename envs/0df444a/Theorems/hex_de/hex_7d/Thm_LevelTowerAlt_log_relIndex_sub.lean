-- Prove2me | Theorems.hex_de.hex_7d.Thm_LevelTowerAlt_log_relIndex_sub
-- name    : LevelTowerAlt.log_relIndex_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:37.393595+00:00
-- url     : https://prove2.me/theorems/de7d2a95-6333-5ee7-a337-3344297959ed
-- title:
--   Level Tower Alt: log rel Index sub
-- statement:
--   The Level Tower Alt construction uses the log rel Index sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L157-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L157-L176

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

theorem LevelTowerAlt.log_relIndex_sub {G : Type} [AddCommGroup G] (X Y B : AddSubgroup G) (hYX : Y ≤ X)
    (h1 : B.relIndex Y ≠ 0) (h2 : Y.relIndex B ≠ 0) (h3 : Y.relIndex X ≠ 0) :
    Real.log (B.relIndex X : ℕ) - Real.log (X.relIndex B : ℕ) =
      Real.log (B.relIndex Y : ℕ) - Real.log (Y.relIndex B : ℕ) + Real.log (Y.relIndex X : ℕ) := by sorry
