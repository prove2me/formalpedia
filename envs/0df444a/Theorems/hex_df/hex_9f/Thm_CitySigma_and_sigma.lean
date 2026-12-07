-- Prove2me | Theorems.hex_df.hex_9f.Thm_CitySigma_and_sigma
-- name    : CitySigma.and_sigma
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:06.396645+00:00
-- url     : https://prove2.me/theorems/df9fc7b1-d8f7-562a-aea0-441900c2026c
-- title:
--   AND composition of Σ-protocols preserves completeness, special soundness and SHVZK
-- statement:
--   For Σ-protocols $S_1,S_2$ with the same challenge set, each of completeness, special soundness, perfect special HVZK and `SimAccepts` holds for `andSigma S₁ S₂` whenever it holds for both $S_1$ and $S_2$.
-- source:
--   Standard; see e.g. Cramer, Damgård, Schoenmakers, Proofs of Partial Knowledge and Simplified Design of Witness Hiding Protocols, CRYPTO 1994, https://doi.org/10.1007/3-540-48658-5_19

import Definitions.hex_13.hex_71.Def_CitySigma

namespace CitySigma

/-- **AND composition.** If `S₁` and `S₂` are complete, special sound, perfectly special-HVZK
and their simulators always accept, then so is `andSigma S₁ S₂` (each property separately). -/
theorem and_sigma {Ch : Type} [Fintype Ch] (S₁ S₂ : SigmaProtocol Ch) :
    (S₁.Complete → S₂.Complete → (andSigma S₁ S₂).Complete) ∧
    (S₁.SpecialSound → S₂.SpecialSound → (andSigma S₁ S₂).SpecialSound) ∧
    (S₁.SHVZK → S₂.SHVZK → (andSigma S₁ S₂).SHVZK) ∧
    (S₁.SimAccepts → S₂.SimAccepts → (andSigma S₁ S₂).SimAccepts) := by sorry

end CitySigma
