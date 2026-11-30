-- Prove2me | Theorems.hex_e0.hex_66.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_bo_hom
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.bo_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:30.529256+00:00
-- url     : https://prove2.me/theorems/e0662cff-25a6-5fd3-96c4-4e42666162ab
-- title:
--   Chart: bo hom
-- statement:
--   The Chart construction uses the bo hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean#L39-L42

import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
import Definitions.hex_8f.hex_02.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.bo_hom {N k : ℕ} {U : Scheme.{0}} {v w : Vec N k U} (u : v ⟶ w) (i : Fin N) :
    U.basicOpen (v.1 i) = U.basicOpen (w.1 i) := by sorry
