-- Prove2me | Theorems.hex_eb.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Down_ScaleMoveB_cw_transport
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB.cw_transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:26.858292+00:00
-- url     : https://prove2.me/theorems/eb175e58-c89e-5059-900b-665b1c39c878
-- title:
--   Scale Move B: cw transport
-- statement:
--   The Scale Move B construction uses the cw transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JScaleMoveB.lean#L94-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JScaleMoveB.lean#L94-L111

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_e9.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JScaleMoveB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB.cw_transport {Wp : Type} [NormedAddCommGroup Wp] {σ : Mat k r → (H →L[ℂ] H)}
    (hσ : Formalism.MainNotions.S.IsURepOn (GV k r) σ) {t : Mat k r} (ht : t ∈ GV k r) {B : H → Wp}
    (hB : Formalism.MainNotions.S.IsCWCont (k := k) (r := r) σ B) :
    Formalism.MainNotions.S.IsCWCont (k := k) (r := r) σ (fun v => B (σ t v)) := by sorry
