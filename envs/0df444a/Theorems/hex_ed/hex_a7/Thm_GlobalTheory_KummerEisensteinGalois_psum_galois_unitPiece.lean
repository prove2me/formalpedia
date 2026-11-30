-- Prove2me | Theorems.hex_ed.hex_a7.Thm_GlobalTheory_KummerEisensteinGalois_psum_galois_unitPiece
-- name    : GlobalTheory.KummerEisensteinGalois.psum_galois_unitPiece
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:34.593695+00:00
-- url     : https://prove2.me/theorems/eda7347c-cd82-5513-a9b9-7c368f4327f4
-- title:
--   Kummer Eisenstein Galois: psum galois unit Piece
-- statement:
--   The Kummer Eisenstein Galois construction uses the psum galois unit Piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PsumGaloisUnitPiece.lean#L87-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PsumGaloisUnitPiece.lean#L87-L123

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_63.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZpowCongrOfModEq
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois

theorem GlobalTheory.KummerEisensteinGalois.psum_galois_unitPiece : ∀ (N p m k : ℕ) [NeZero p] (K : Type) [Field K] [CharZero K]
    (ψ : DirichletCharacter K (p ^ m)) (c d : ℤ) (w w' : ℤ × ℤ)
    (ζ : K) (β : (ZMod (p ^ m))ˣ → ℕ), p.Prime → 0 < N → Nat.Coprime p N → 1 ≤ m → IsPrimitiveRoot ζ (N * p ^ m) →
    (∀ b, ((β b : ℕ) : ZMod (p ^ m)) = b ∧ ((β b : ℕ) : ZMod N) = 1) →
    ∀ r : ℕ, ∑ b : (ZMod (p ^ m))ˣ, ψ b * pieceT N p m m k (1 : DirichletCharacter K (p ^ m)) c d w w' (ζ ^ β b)
        ((unitSet p m).filter (fun γ => (γ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))).det = 1)) r =
      pieceT N p m m k ψ c d w w' ζ (unitSet p m) r := by sorry
