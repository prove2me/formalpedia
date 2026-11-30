-- Prove2me | Theorems.hex_eb.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_rowBound_loop
-- name    : Formalism.MainNotions.BridgeLemma.rowBound_loop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:05:03.855716+00:00
-- url     : https://prove2.me/theorems/eb1ab860-5daa-4a12-969e-3d774d15eaec
-- title:
--   Bridge Lemma: row Bound loop
-- statement:
--   The Bridge Lemma construction uses the row Bound loop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfEquivalentStatement.lean#L138-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfEquivalentStatement.lean#L138-L190

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)

theorem Formalism.MainNotions.BridgeLemma.rowBound_loop {Bn Bd : ℕ → ℝ} {B1 : ℝ}
    (hn : ∀ s, 2 ≤ s → s ≤ D.R.k → RowBound X Y (clsND X s) (Bn s))
    (hd : ∀ s, 2 ≤ s → s ≤ D.R.k → RowBound X Y (clsDeg X s) (Bd s))
    (h1 : RowBound X Y clsOne B1) :
    RowBound X Y (loopP D.s) ((∑ s ∈ Finset.Icc 2 D.R.k, Bn s) + (∑ s ∈ Finset.Icc 2 D.R.k, Bd s) + B1) := by sorry
