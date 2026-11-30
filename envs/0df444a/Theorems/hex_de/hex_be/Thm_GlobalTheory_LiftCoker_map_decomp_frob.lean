-- Prove2me | Theorems.hex_de.hex_be.Thm_GlobalTheory_LiftCoker_map_decomp_frob
-- name    : GlobalTheory.LiftCoker.map_decomp_frob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:27:40.163651+00:00
-- url     : https://prove2.me/theorems/debe546a-239e-42ef-a283-f8e277f0094d
-- title:
--   Lift Coker: map decomp frob
-- statement:
--   The Lift Coker construction uses the map decomp frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealFrobeniusLeMapExpand.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealFrobeniusLeMapExpand.lean#L10-L18

import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_3f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
noncomputable section
open GlobalTheory GlobalTheory.LiftCoker

theorem GlobalTheory.LiftCoker.map_decomp_frob {O K : Type} [CommRing O] [NormedField K] [Algebra O K] (l : ℕ) [Fact l.Prime]
    {f : O⟦X⟧} {g : Fin l → O⟦X⟧}
    (h : f = ∑ j : Fin l, X ^ j.val * PowerSeries.expand l (Fact.out : l.Prime).ne_zero (g j)) :
    PowerSeries.map (algebraMap O K) f =
      ∑ j : Fin l, X ^ j.val * frob K l (PowerSeries.map (algebraMap O K) (g j)) := by sorry
