-- Prove2me | Theorems.hex_f2.hex_ef.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_single
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.TrI.lc_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:52:34.502077+00:00
-- url     : https://prove2.me/theorems/f2ef29e5-d331-5486-87eb-7ea3d645106c
-- title:
--   Tr I: lc single
-- statement:
--   The Tr I construction uses the lc single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/ExistsConj.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/ExistsConj.lean#L32-L33

import Definitions.hex_1a.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbitBaseIdempotentRank
import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable {r : ℕ} (s : Fin r → Matrix (Fin N) (Fin N) k)

theorem PositivityTheory.RgUd.TP.Desc.Piece.TrI.lc_single (j : Fin r) : lc s (Pi.single j 1) = s j := by sorry
