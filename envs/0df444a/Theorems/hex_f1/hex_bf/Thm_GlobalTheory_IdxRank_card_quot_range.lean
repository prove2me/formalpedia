-- Prove2me | Theorems.hex_f1.hex_bf.Thm_GlobalTheory_IdxRank_card_quot_range
-- name    : GlobalTheory.IdxRank.card_quot_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:08:03.21191+00:00
-- url     : https://prove2.me/theorems/f1bfc22d-57e6-5fda-b25e-0d8dc9e93435
-- title:
--   Idx Rank: card quot range
-- statement:
--   The Idx Rank construction uses the card quot range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardQuotMatrixRangeDvrEqResiduePowCorank.lean#L16-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardQuotMatrixRangeDvrEqResiduePowCorank.lean#L16-L83

import Mathlib
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_53.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke GlobalTheory.SatakeInv
open GlobalTheory GlobalTheory.IdxRank

theorem GlobalTheory.IdxRank.card_quot_range (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] (r : ℕ) (A : Matrix (Fin r) (Fin r) O)
    (hA : IsLocalRing.maximalIdeal O • (⊤ : Submodule O (Fin r → O)) ≤
      LinearMap.range A.mulVecLin) :
    Nat.card ((Fin r → O) ⧸ LinearMap.range A.mulVecLin) =
      qRes O ^ (r - (A.map (IsLocalRing.residue O)).rank) := by sorry
