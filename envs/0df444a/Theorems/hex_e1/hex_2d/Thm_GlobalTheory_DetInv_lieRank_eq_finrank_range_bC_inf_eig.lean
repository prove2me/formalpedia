-- Prove2me | Theorems.hex_e1.hex_2d.Thm_GlobalTheory_DetInv_lieRank_eq_finrank_range_bC_inf_eig
-- name    : GlobalTheory.DetInv.lieRank_eq_finrank_range_bC_inf_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:53.920018+00:00
-- url     : https://prove2.me/theorems/e12d4c19-5684-49e4-a86b-a54af9a4318c
-- title:
--   Det Inv: lie Rank eq finrank range b C inf eig
-- statement:
--   The Det Inv construction uses the lie Rank eq finrank range b C inf eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRankEqFinrankEigenInter.lean#L7-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRankEqFinrankEigenInter.lean#L7-L57

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.lieRank_eq_finrank_range_bC_inf_eig : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C]
    [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p) (Λ : Type) [CommRing Λ]
    [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ) (σ : Λ →+* O),
    D.lieRank σ = Module.finrank C ↥(LinearMap.range (bC C D) ⊓ eig C (actT D) σ) := by sorry
