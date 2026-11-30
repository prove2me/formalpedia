-- Prove2me | Theorems.hex_f7.hex_47.Thm_Formalism_MainNotions_Inhab_allOf_eq
-- name    : Formalism.MainNotions.Inhab.allOf_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:02:50.451778+00:00
-- url     : https://prove2.me/theorems/f747c0e0-155e-5a4f-a19a-cd31e76c637f
-- title:
--   Inhab: all Of eq
-- statement:
--   The Inhab construction uses the all Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L156-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L156-L173

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.allOf_eq {D D' : D7} {L : SizeData₂ D} {L' : SizeData₂ D'} (X : G.Inst D L) (X' : G.Inst D' L')
    (hR : D.R = D'.R) (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val)
    (hT2 : D.host.T2 = D'.host.T2) (hu0 : D.host.u0.val = D'.host.u0.val)
    (hcls : D.host.cls = D'.host.cls)
    (hhP : ∀ p, (G.hP D p).val = (G.hP D' p).val)
    (hsc : L.sc = L'.sc) (hSc : L.Sc = L'.Sc) (heta : L.etaSz = L'.etaSz)
    (hbs : ∀ (h t : G.HH D) (h' t' : G.HH D'), h.val = h'.val → t.val = t'.val → (X.bs h t).val = (X'.bs h' t').val)
    (hoff : ∀ j c (t : G.HH D) (t' : G.HH D'), t.val = t'.val → X.off j (c, t) = X'.off j (c, t'))
    (hkap : X.kapI = X'.kapI) (hep : X.ep = X'.ep)
    (haT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.aT t = L'.aT t')
    (hbT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.bT t = L'.bT t') : allOf X = allOf X' := by sorry
