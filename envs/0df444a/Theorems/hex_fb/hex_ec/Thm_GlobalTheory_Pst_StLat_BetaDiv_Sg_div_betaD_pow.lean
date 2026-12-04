-- Prove2me | Theorems.hex_fb.hex_ec.Thm_GlobalTheory_Pst_StLat_BetaDiv_Sg_div_betaD_pow
-- name    : GlobalTheory.Pst.StLat.BetaDiv.Sg_div_betaD_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:34:36.220747+00:00
-- url     : https://prove2.me/theorems/fbece09d-6ded-574a-b363-1d4394a54bc9
-- title:
--   Beta Div: Sg div beta D pow
-- statement:
--   The Beta Div construction uses the Sg div beta D pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AinfAdjoinBetaImageDivBetaPow.lean#L77-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AinfAdjoinBetaImageDivBetaPow.lean#L77-L94

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_NonemptyAlgebra
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_41.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AinfAdjoinBetaImageDivBetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat GlobalTheory.Pst.StLat.BetaDiv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.StLat.BetaDiv.Sg_div_betaD_pow : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), ϖ.untilt = ((l : ℕ) : Per.OC l) → Per.kerP l = Ideal.span {beta ϖ} →
  (∀ n : ℕ, Per.FilP l n = Ideal.span {betaD ϖ ^ n}) →
  ∀ s ∈ Sg ϖ, ∀ i : ℕ, betaD ϖ ^ i ∣ s → ∃ s' ∈ Sg ϖ, s = betaD ϖ ^ i * s' := by sorry
