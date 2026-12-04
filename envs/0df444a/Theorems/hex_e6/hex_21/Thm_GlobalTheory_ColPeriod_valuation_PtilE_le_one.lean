-- Prove2me | Theorems.hex_e6.hex_21.Thm_GlobalTheory_ColPeriod_valuation_PtilE_le_one
-- name    : GlobalTheory.ColPeriod.valuation_PtilE_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:38.043929+00:00
-- url     : https://prove2.me/theorems/e621e407-b6d8-5096-950c-a65dc6cbad09
-- title:
--   Col Period: valuation Ptil E le one
-- statement:
--   The Col Period construction uses the valuation Ptil E le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L268-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L268-L305

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV Polynomial
open scoped Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)

theorem GlobalTheory.ColPeriod.valuation_PtilE_le_one (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (u : Pr.Word) (hS : Pr.T u ∈ S)
    (hB : Br.BrIntegral X.K (N_m_succ R) (W.lamTrue u R.m) W.sgTrue)
    (hI : ∀ τ, Br.Interlace (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ))
    (hSh : ∀ τ, Br.SameShift (W.lamTrue u R.m τ) (W.sgTrue τ))
    (P : LevFam X.E X.K R.r Pr.vGs) (hP : (mtildeGSD W Ch sel mu P).Ok) {p : ℕ} (hp : p.Prime) (hpT : Pr.T u ≠ p)
    (hb : 2 * X.f * R.N R.m + 1 < p) (w : HeightOneSpectrum (𝓞 X.K)) (hw : ((p : ℕ) : 𝓞 X.K) ∈ w.asIdeal)
    (ψ : (evGSD W Ch sel mu P u).EqFun) (hψ : ∀ d, ψ.1 d ∈ localization₂ w.asIdeal ((evGSD W Ch sel mu P u).Del d))
    (F : MtildeV W Ch sel mu P) (hF : F ∈ MtildeL W Ch sel mu P) :
    w.valuation X.K (PtilE W Ch sel mu P hP u ψ F) ≤ 1 := by sorry
