-- Prove2me | Theorems.hex_ed.hex_12.Thm_GlobalTheory_TopInv_PhiGS_add
-- name    : GlobalTheory.TopInv.PhiGS_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:17:12.886386+00:00
-- url     : https://prove2.me/theorems/ed12f252-6bbd-5eec-baac-8f4406677615
-- title:
--   Top Inv: Phi GS add
-- statement:
--   The Top Inv construction uses the Phi GS add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L180-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L180-L205

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}
variable [StarRing E]

theorem GlobalTheory.TopInv.PhiGS_add (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K)
    (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ rS r t j c' n' n : ℕ) (hc : c' = 0) (x z : HomE E (n' + c') (n + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / q)) :
    PhiGS q ψ₀ χ k₀ rS r t j c' n' 0 n (x + z) = PhiGS q ψ₀ χ k₀ rS r t j c' n' 0 n x := by sorry
