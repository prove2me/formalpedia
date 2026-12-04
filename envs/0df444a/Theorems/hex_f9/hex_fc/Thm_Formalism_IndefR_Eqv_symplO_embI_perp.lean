-- Prove2me | Theorems.hex_f9.hex_fc.Thm_Formalism_IndefR_Eqv_symplO_embI_perp
-- name    : Formalism.IndefR.Eqv.symplO_embI_perp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:03:59.061578+00:00
-- url     : https://prove2.me/theorems/f9fc6c48-6ff5-5df6-abb6-588202fd7c6f
-- title:
--   Eqv: sympl O emb I perp
-- statement:
--   The Eqv construction uses the sympl O emb I perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L79-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L79-L104

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.symplO_embI_perp (S T : HSp D) {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    {x : Matrix (Fin T.rank) (Fin S.rank) D.host.E} (hx : IsPerpI S T C x) (a : Mx D r S.rank) :
    symplO S T (embI S T C a) (ratW T S x) = 0 := by sorry
