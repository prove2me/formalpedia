-- Prove2me | Theorems.hex_e9.hex_ae.Thm_DeciSigma1_Holes_Periodic_AdmissibleDeletion_canonicalCut_eq_greatestPreimage
-- name    : DeciSigma1.Holes.Periodic.AdmissibleDeletion.canonicalCut_eq_greatestPreimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:45:21.145461+00:00
-- url     : https://prove2.me/theorems/e9ae6124-86dd-4435-9a5d-945454e471f9
-- title:
--   Admissible Deletion: canonical Cut eq greatest Preimage
-- statement:
--   The Admissible Deletion construction uses the canonical Cut eq greatest Preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Pieces.lean#L524-L529
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Pieces.lean#L524-L529

module
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_2b.hex_aa.Def_LeanPool_DeciSigma1_Holes_Periodic_Deletion
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_b9.hex_ee.Def_LeanPool_DeciSigma1_Holes_Periodic_Pieces
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Periodic
open DeciSigma1.Readers DeciSigma1.Words
open DeciSigma1.Readers.Table
variable {α S : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α} {ρ : List α}
open DeciSigma1.Holes.Periodic.AdmissibleDeletion
variable {N : ℕ} {x : Piece W ρ.length → ℕ} (hx : AdmissibleDeletion W ρ N x)
include hx

theorem DeciSigma1.Holes.Periodic.AdmissibleDeletion.canonicalCut_eq_greatestPreimage {l : Fin k} {c c' : ℕ} (h :
    CanonicalCut (W := W) (ρ := ρ) (N := N) (x := x) l c c') :
    greatestPreimage (deletedPositions W ρ N x l) c' = c := by sorry
