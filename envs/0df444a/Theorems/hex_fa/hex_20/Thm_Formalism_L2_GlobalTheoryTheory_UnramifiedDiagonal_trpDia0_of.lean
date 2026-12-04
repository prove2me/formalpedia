-- Prove2me | Theorems.hex_fa.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_trpDia0_of
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.trpDia0_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:57:08.610013+00:00
-- url     : https://prove2.me/theorems/fa209034-4d16-5ca3-b313-75a3c987e71a
-- title:
--   Unramified Diagonal: trp Dia0 of
-- statement:
--   The Unramified Diagonal construction uses the trp Dia0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/TrpDia.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/TrpDia.lean#L98-L101

import Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
import Definitions.hex_18.hex_14.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_TrpDia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.trpDia0_of (T : Forms0 D u) (hU : UpDiaSame0F T) (hE : EDiaSame0F T) : TraceDiamondInvariantLevelZero D u := by sorry
