-- Prove2me | Theorems.hex_f9.hex_b3.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_lin_of_lim
-- name    : Formalism.L2.FormalSeriesBounds.StartSelf.lin_of_lim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:20.779136+00:00
-- url     : https://prove2.me/theorems/f9b3e52f-0769-5526-96be-8083d00ba116
-- title:
--   Start Self: lin of lim
-- statement:
--   The Start Self construction uses the lin of lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePStartSelf.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePStartSelf.lean#L111-L123

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}

theorem Formalism.L2.FormalSeriesBounds.StartSelf.lin_of_lim (Y : FBChart C V O dd) {I0 : Type} [Fintype I0] (p : SelfData Y d I0) (M : ℕ → O) (ε : O)
    (hε1 : ∀ a, V.MM (p.em a ε - 1)) (t : ZMod d → C) (ht : ∀ a, Tends V (fun n => p.em a (M n)) (t a))
    (φ : Pt C 1 dd) (hT : ∀ i, TendsS V (fun n => Y.B.A.act (M n * ε ^ V.l ^ n) i) (φ i)) (c : I0) :
    linAct φ (p.e c) = t (p.ty0 c) • p.e c := by sorry
