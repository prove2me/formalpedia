-- Prove2me | Theorems.hex_ec.hex_00.Thm_LevelTowerAlt_Bdd_isPsh_ext
-- name    : LevelTowerAlt.Bdd.isPsh_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:51:54.085694+00:00
-- url     : https://prove2.me/theorems/ec00a486-9060-5f74-9b64-32f98db5a5bf
-- title:
--   Bdd: is Psh ext
-- statement:
--   The Bdd construction uses the is Psh ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LimsupAddTendsto.lean#L136-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LimsupAddTendsto.lean#L136-L175

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd

theorem LevelTowerAlt.Bdd.isPsh_ext {n : ℕ} {T : Set (Fin n → ℂ)} (hT : IsOpen T) (hT1 : T ⊆ ball 0 1) (S : Finset (Fin n))
    {q g g' : (Fin n → ℂ) → ℝ} {C : ℝ} (hq : ContinuousOn q T) (hg : ∀ v ∈ T \ coordDiv S, |g v| ≤ C)
    (hc : ContinuousOn (fun v => q v + g v) (T \ coordDiv S)) (hp : IsPsh (T \ coordDiv S) fun v => q v + g v)
    (h1 : ∀ v ∈ T \ coordDiv S, g' v = g v)
    (h2 : ∀ v ∈ T, v ∈ coordDiv S → g' v = limsup g (𝓝[T \ coordDiv S] v)) :
    IsPsh T fun v => q v + g' v := by sorry
