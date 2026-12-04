-- Prove2me | Theorems.hex_ef.hex_1d.Thm_P2M_Formalism_L2_SG_Pf_StabIntSh__p_ne_152ee9235631
-- name    : P2M_Formalism_L2_SG_Pf_StabIntSh__p_ne_152ee9235631
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:58:32.756369+00:00
-- url     : https://prove2.me/theorems/ef1da758-b313-5257-bbaf-185e9082b164
-- title:
--   P2 M Formalism L2 SG Pf Stab Int Sh  p ne 152ee9235631: P2 M Formalism L2 SG Pf Stab Int Sh  p ne 152ee9235631
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Int Sh  p ne 152ee9235631 construction uses the P2 M Formalism L2 SG Pf Stab Int Sh  p ne 152ee9235631 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L39-L43

import Mathlib
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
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
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA

theorem P2M_Formalism_L2_SG_Pf_StabIntSh__p_ne_152ee9235631 : γp δ p ≠ 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabIntSh».«γp_ne» := P2M_Formalism_L2_SG_Pf_StabIntSh__p_ne_152ee9235631
