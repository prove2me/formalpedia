-- Prove2me | Theorems.hex_f1.hex_cb.Thm_Formalism_IndefR_Links_EvTie_evTie_of_det
-- name    : Formalism.IndefR.Links.EvTie.evTie_of_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:39:59.005099+00:00
-- url     : https://prove2.me/theorems/f1cb7097-dbd7-5797-b80e-aab16181c602
-- title:
--   Ev Tie: ev Tie of det
-- statement:
--   The Ev Tie construction uses the ev Tie of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean#L72-L77

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Links.EvTie
open Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Links.EvTie.evTie_of_det {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
    {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} (F : Face3 D A3) (X : CxData A3.fam3.amb3)
    (hdet : ∀ t, IsUnit ((A3.A.fam.R t).HZ (A3.A.fam.lvl F.P1 F.ψ1) (X.zs.Z t)).det) :
    X.EVTie F.cr F.cv (F.eV X.zs) := by sorry
