-- Prove2me | Theorems.hex_fd.hex_25.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_residue_eq_zero_iff_toK_eq_zero
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.residue_eq_zero_iff_toK_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:37.836025+00:00
-- url     : https://prove2.me/theorems/fd25250c-f370-56f4-9971-1639b228387e
-- title:
--   etale Colimit: residue eq zero iff to K eq zero
-- statement:
--   The etale Colimit construction uses the residue eq zero iff to K eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L367-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L367-L368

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

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.residue_eq_zero_iff_toK_eq_zero (y : etaleColimit R K) : residue _ y = 0 ↔ toK y = 0 := by sorry
