-- Prove2me | Theorems.hex_e4.hex_b4.Thm_GlobalTheory_DatumLaw_SuppG_source
-- name    : GlobalTheory.DatumLaw.SuppG.source
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:04:58.197186+00:00
-- url     : https://prove2.me/theorems/e4b42260-031a-5f88-83bb-5da85569aec8
-- title:
--   Supp G: source
-- statement:
--   The Supp G construction uses the source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L348-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L348-L365

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {a b n : ℕ} {A B C : ℕ → ℕ → E}
variable {k rS r t : ℕ}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)

theorem GlobalTheory.DatumLaw.SuppG.source {i : ℕ} (hr : k + rS ≤ r) (hb : r + i * t ≤ b) (h : IsMul (r + i * t) A B C)
    (hA : SuppG P k rS r t b (r + i * t) A) (hB : LevG P k rS r t (r + i * t) B) (hu : IsUnit (redP P (dT B (r + i * t)))) :
    SuppG P k rS r t b (r + i * t) C ∧
      valG ψ χ k r t i C * unitV (χ i) (dT B (r + i * t)) = lamGvS ψ χ k r t i B * valG ψ χ k r t i A := by sorry
