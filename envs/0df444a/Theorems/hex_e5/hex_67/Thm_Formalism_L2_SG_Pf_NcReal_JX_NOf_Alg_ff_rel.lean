-- Prove2me | Theorems.hex_e5.hex_67.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_ff_rel
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.ff_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:19:29.536362+00:00
-- url     : https://prove2.me/theorems/e5672145-3389-568e-9949-29bddca16b80
-- title:
--   Alg: ff rel
-- statement:
--   The Alg construction uses the ff rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NOfibAlg.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NOfibAlg.lean#L184-L190

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
variable {D : D7} (X : HidaSetting D)
variable {X} {u : D.what₂.Word} {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.ff_rel (hn : NFl X u n) (a c : Fin D.R.rS) :
    ((Aq X n)ᴴ * Bq (X := X) n + (Bq (X := X) n)ᴴ * Aq X n) a c +
      (VS D).hT (pW X (n (X.fY a))) (pW X (n (X.fY c))) = 0 := by sorry
