-- Prove2me | Theorems.hex_fe.hex_59.Thm_GlobalTheory_TopInv_PhiG_add
-- name    : GlobalTheory.TopInv.PhiG_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:17:17.021409+00:00
-- url     : https://prove2.me/theorems/fe59b368-a6e4-5551-8eb7-aeb857ae0905
-- title:
--   Top Inv: Phi G add
-- statement:
--   The Top Inv construction uses the Phi G add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L155-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L155-L178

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

theorem GlobalTheory.TopInv.PhiG_add (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K)
    (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (sharp : Bool) (k₀ r t j c' n' n : ℕ) (hc : c' = 0) (x z : HomE E (n' + c') (n + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / q)) :
    PhiG q ψ₀ χ sharp k₀ r t j c' n' 0 n (x + z) = PhiG q ψ₀ χ sharp k₀ r t j c' n' 0 n x := by sorry
