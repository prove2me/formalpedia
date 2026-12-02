-- Prove2me | Theorems.hex_ec.hex_79.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_monic_lift
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_monic_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:19.19947+00:00
-- url     : https://prove2.me/theorems/ec79e9d3-9f93-5b07-a118-7a1dcd8516ad
-- title:
--   etale Colimit: exists monic lift
-- statement:
--   The etale Colimit construction uses the exists monic lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L370-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L370-L382

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_monic_lift (F : (etaleColimit R K)[X]) (hF : F.Monic) :
    ∃ (X : PointedEtale R K) (q : X[X]), q.Monic ∧ q.map (of X) = F := by sorry
