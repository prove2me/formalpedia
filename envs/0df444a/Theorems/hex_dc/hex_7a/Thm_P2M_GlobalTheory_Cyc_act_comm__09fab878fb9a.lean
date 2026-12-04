-- Prove2me | Theorems.hex_dc.hex_7a.Thm_P2M_GlobalTheory_Cyc_act_comm__09fab878fb9a
-- name    : P2M_GlobalTheory_Cyc_act_comm__09fab878fb9a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:45.843212+00:00
-- url     : https://prove2.me/theorems/dc7a93cd-bf36-5eca-8600-8fa3a6ef59a8
-- title:
--   P2 M Global Theory Cyc act comm  09fab878fb9a: P2 M Global Theory Cyc act comm  09fab878fb9a
-- statement:
--   The P2 M Global Theory Cyc act comm  09fab878fb9a construction uses the P2 M Global Theory Cyc act comm  09fab878fb9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GeomSumOneAddPrime.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GeomSumOneAddPrime.lean#L102-L103

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]

theorem P2M_GlobalTheory_Cyc_act_comm__09fab878fb9a (c c' : ℤ_[l]) (a) : act l O c (act l O c' a) = act l O c' (act l O c a) := by sorry

alias «GlobalTheory».«Cyc».«act_comm'» := P2M_GlobalTheory_Cyc_act_comm__09fab878fb9a
