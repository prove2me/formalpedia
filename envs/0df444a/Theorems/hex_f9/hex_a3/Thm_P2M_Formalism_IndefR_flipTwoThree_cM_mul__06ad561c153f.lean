-- Prove2me | Theorems.hex_f9.hex_a3.Thm_P2M_Formalism_IndefR_flipTwoThree_cM_mul__06ad561c153f
-- name    : P2M_Formalism_IndefR_flipTwoThree_cM_mul__06ad561c153f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:10.772902+00:00
-- url     : https://prove2.me/theorems/f9a31550-4a3b-51d2-9266-ca775604b686
-- title:
--   P2 M Formalism Indef R flip Two Three c M mul  06ad561c153f: P2 M Formalism Indef R flip Two Three c M mul  06ad561c153f
-- statement:
--   The P2 M Formalism Indef R flip Two Three c M mul  06ad561c153f construction uses the P2 M Formalism Indef R flip Two Three c M mul  06ad561c153f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L32-L33

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem P2M_Formalism_IndefR_flipTwoThree_cM_mul__06ad561c153f {n : ℕ} (x y : Matrix (Fin n) (Fin n) (AE D)) : cM (x * y) = cM x * cM y := by sorry

alias «Formalism».«IndefR».«flipTwoThree».«cM_mul'» := P2M_Formalism_IndefR_flipTwoThree_cM_mul__06ad561c153f
