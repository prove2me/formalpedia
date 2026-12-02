-- Prove2me | Theorems.hex_e5.hex_e6.Thm_LateralTheory_E_SimplicialPieceRelations_chains_f
-- name    : LateralTheory.E.SimplicialPieceRelations.chains_f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:55:56.095878+00:00
-- url     : https://prove2.me/theorems/e5e67985-b337-57ac-b911-39215455b3f6
-- title:
--   Simplicial Piece Relations: chains f
-- statement:
--   The Simplicial Piece Relations construction uses the chains f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceRelations.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceRelations.lean#L63-L68

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_90.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.SimplicialPieceRelations
variable {R : Type} [CommRing R]

theorem LateralTheory.E.SimplicialPieceRelations.chains_f (U E : Spc) (u : U ⟶ E) (p : ℕ) :
    ((chains R).map u).f (-(p : ℤ)) =
      (chainsXIso R U p).hom ≫ (free R).map (u.app (Opposite.op (SimplexCategory.mk p))) ≫ (chainsXIso R E p).inv := by sorry
