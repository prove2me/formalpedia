-- Prove2me | Theorems.hex_ff.hex_05.Thm_Formalism_L2_S_Pv_FolnerAbs_map_cjB
-- name    : Formalism.L2.S.Pv.FolnerAbs.map_cjB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:41.648604+00:00
-- url     : https://prove2.me/theorems/ff0594ef-da1f-5bdf-8c23-c94210ba4d07
-- title:
--   Folner Abs: map cj B
-- statement:
--   The Folner Abs construction uses the map cj B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerAbs.lean#L108-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerAbs.lean#L108-L149

import Mathlib
import Definitions.hex_cd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyAbs
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem Formalism.L2.S.Pv.FolnerAbs.map_cjB {S : Set G} {μ : Measure G} (hμ : LeftHaarSub S μ) (b : G) (hb : ∀ s, s ∈ S ↔ cjB b s ∈ S) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map (cjB b) = c • μ := by sorry
