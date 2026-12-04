-- Prove2me | Theorems.hex_e8.hex_73.Thm_Formalism_L2_SG_Pf_StabIntSh_intLow_iff_G
-- name    : Formalism.L2.SG.Pf.StabIntSh.intLow_iff_G
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:30.414195+00:00
-- url     : https://prove2.me/theorems/e873d039-ca7f-5f7e-ab92-b304b411d75c
-- title:
--   Stab Int Sh: int Low iff G
-- statement:
--   The Stab Int Sh construction uses the int Low iff G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L137-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L137-L157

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
include hA hs

theorem Formalism.L2.SG.Pf.StabIntSh.intLow_iff_G {a b : MatR D} (ha : IsLoUni a) (hb : IsUpUni b) :
    Formalism.MainNotions.S.TieN.IntLow (M p) (StabShape.lOf δ M p a b) ↔
      ∀ i j : Fin (D.R.rS + 1), j < i →
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).1 ∈ 𝒪[(D.s.atP p).Fp] ∧
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).2 ∈ 𝒪[(D.s.atP p).Fp] ∧
        ∃ t ∈ 𝒪[(D.s.atP p).Fp], γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).1 -
          γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).2 = (g.q : (D.s.atP p).Fp) * t := by sorry
