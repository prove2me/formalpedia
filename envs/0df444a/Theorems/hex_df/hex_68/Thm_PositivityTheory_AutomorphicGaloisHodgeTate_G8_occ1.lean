-- Prove2me | Theorems.hex_df.hex_68.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occ1
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.occ1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:31:39.347153+00:00
-- url     : https://prove2.me/theorems/df687fa1-4791-423e-9aa1-1826c1e4ebf9
-- title:
--   G8: occ1
-- statement:
--   The G8 construction uses the occ1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L58-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L58-L112

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.occ1 {Γ m n d J : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq m] [DecidableEq n]
    (a : Γ → C →+* C) (R : Γ → Matrix m m k) (Φ : Matrix m n C) (hΦi : Function.Injective Φ.mulVec) (w : Γ → n → C)
    (hΦ : ∀ σ, (R σ).map (algebraMap k C) * Φ.map (a σ) = Φ * diagonal (w σ))
    (TV : J → Matrix m m k) (TH : J → Matrix n n k)
    (hT : ∀ j, (TV j).map (algebraMap k C) * Φ = Φ * (TH j).map (algebraMap k C)) (θ : J → k)
    (y : n → k) (hy : y ≠ 0) (c : Γ → C) (hw : ∀ σ p, y p ≠ 0 → w σ p = c σ)
    (he : ∀ j, (TH j - θ j • (1 : Matrix n n k)) ^ 1 *ᵥ y = 0)
    (B : Matrix m d k) (hBi : Function.Injective B.mulVec)
    (hB : ∀ v : m → k, (∀ j, (TV j - θ j • (1 : Matrix m m k)) ^ 1 *ᵥ v = 0) → ∃ u, B *ᵥ u = v)
    (ρ : Γ → Matrix d d k) (hρ : ∀ σ, R σ * B = B * ρ σ) :
    ∃ z : d → C, z ≠ 0 ∧ ∀ σ, (∀ p, a σ (algebraMap k C (y p)) = algebraMap k C (y p)) →
      (∀ p q, a σ (algebraMap k C (B p q)) = algebraMap k C (B p q)) →
      (ρ σ).map (algebraMap k C) *ᵥ (fun q => a σ (z q)) = c σ • z := by sorry
