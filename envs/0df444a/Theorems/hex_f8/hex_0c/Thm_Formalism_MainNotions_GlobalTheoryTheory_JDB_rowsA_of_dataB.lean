-- Prove2me | Theorems.hex_f8.hex_0c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of_dataB
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.rowsA_of_dataB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:44.53145+00:00
-- url     : https://prove2.me/theorems/f80c6c96-a13e-56e1-82e6-036a38a91f36
-- title:
--   JDB: rows A of data B
-- statement:
--   The JDB construction uses the rows A of data B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L317-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L317-L327

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.rowsA_of_dataB {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x)
    (C0 Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hB : StandardLattice.DataB D L.sc C0 Δ w) : StandardLattice.RowsA D L.sc C0 Δ := by sorry
