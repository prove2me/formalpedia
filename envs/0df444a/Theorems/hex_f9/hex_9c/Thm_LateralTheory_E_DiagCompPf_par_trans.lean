-- Prove2me | Theorems.hex_f9.hex_9c.Thm_LateralTheory_E_DiagCompPf_par_trans
-- name    : LateralTheory.E.DiagCompPf.par_trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:15.85458+00:00
-- url     : https://prove2.me/theorems/f99cc786-5321-5e70-8407-e58d4ec22d76
-- title:
--   Diag Comp Pf: par trans
-- statement:
--   The Diag Comp Pf construction uses the par trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagCompPf.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagCompPf.lean#L19-L25

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_26.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_DiagCompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.DiagCompPf

theorem LateralTheory.E.DiagCompPf.par_trans {B : Type} [CommRing B] (I : Ideal B) {P Q R : PartDiagCut.Part (B ⧸ I)} (h1 : P ≤ Q) (h2 : Q ≤ R) (e : R.1) :
    par (h1.trans h2) e = par h1 (par h2 e) := by sorry
