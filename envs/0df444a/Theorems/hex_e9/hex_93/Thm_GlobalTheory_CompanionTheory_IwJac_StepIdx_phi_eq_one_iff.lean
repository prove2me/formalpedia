-- Prove2me | Theorems.hex_e9.hex_93.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_phi_eq_one_iff
-- name    : GlobalTheory.CompanionTheory.IwJac.StepIdx.phi_eq_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:07:54.402415+00:00
-- url     : https://prove2.me/theorems/e993f035-3b4c-5a6b-81c4-e4fd68a4e419
-- title:
--   Step Idx: phi eq one iff
-- statement:
--   The Step Idx construction uses the phi eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationRelIndexEqResidueCardPow.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationRelIndexEqResidueCardPow.lean#L198-L203

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwJac.StepIdx.phi_eq_one_iff {ϖ : kˣ} (h : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) (d : ℕ) (g : filt ϖ x d) :
    phi h hx d g = 1 ↔ ∀ p : diagPairs n d, valuation k ((g.1 : Matrix (Fin n) (Fin n) k) p.1.1 p.1.2) ≤
      valuation k (((ϖ ^ (x p.1.1 - x p.1.2) : kˣ)) : k) := by sorry
