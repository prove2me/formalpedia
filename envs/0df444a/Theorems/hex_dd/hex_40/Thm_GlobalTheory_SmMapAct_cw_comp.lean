-- Prove2me | Theorems.hex_dd.hex_40.Thm_GlobalTheory_SmMapAct_cw_comp
-- name    : GlobalTheory.SmMapAct.cw_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:30:13.513043+00:00
-- url     : https://prove2.me/theorems/dd408a20-c83a-4d6d-9e4c-386a33de1719
-- title:
--   Sm Map Act: cw comp
-- statement:
--   The Sm Map Act construction uses the cw comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothMapsClosure.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothMapsClosure.lean#L70-L74

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_0a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SmMapAct
open PI.UpqRep
variable {k r : ℕ}

theorem GlobalTheory.SmMapAct.cw_comp {Wp : Type} [NormedAddCommGroup Wp] {R R' : Rep k r} {T : R.H → R'.H} {Bm : R'.H → Wp}
    (hT : SmMap R R' T) (hB : PI.BesselMapUniq.IsCWCont (k := k) (r := r) R'.σ Bm) :
    PI.BesselMapUniq.IsCWCont (k := k) (r := r) R.σ (fun v => Bm (T v)) := by sorry
