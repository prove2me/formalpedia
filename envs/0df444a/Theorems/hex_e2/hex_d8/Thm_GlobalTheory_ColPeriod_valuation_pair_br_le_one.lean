-- Prove2me | Theorems.hex_e2.hex_d8.Thm_GlobalTheory_ColPeriod_valuation_pair_br_le_one
-- name    : GlobalTheory.ColPeriod.valuation_pair_br_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:22.168382+00:00
-- url     : https://prove2.me/theorems/e2d8840c-03f1-5942-b93d-3089db82db00
-- title:
--   Col Period: valuation pair br le one
-- statement:
--   The Col Period construction uses the valuation pair br le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L169-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L169-L192

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.ColPeriod.valuation_pair_br_le_one {X : Fields} {N n : ℕ} (hN : N = n + 1) (lam : X.Tau → DomWeight N)
    (sg : X.Tau → DomWeight n) (hB : Br.BrIntegral X.K hN lam sg) (hI : ∀ τ, Br.Interlace hN (lam τ) (sg τ))
    (hS : ∀ τ, Br.SameShift (lam τ) (sg τ)) {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} {pi : 𝓞 X.E}
    (hT : ∀ P : ST, cO X.E pi ∉ P.1.asIdeal) (hG : ∀ v : SG, pi ∉ v.1.asIdeal) {p : ℕ}
    (hp : ∀ Q ∈ ST, ((p : ℕ) : 𝓞 X.E) ∉ Q.asIdeal) (w : HeightOneSpectrum (𝓞 X.K))
    (hw : ((p : ℕ) : 𝓞 X.K) ∈ w.asIdeal) (t : X.Tau → X.K) (ht : ∀ τ, w.valuation X.K (t τ) = 1)
    (d : DecoSet X.E n ∅ SG) {x : VV X.K lam}
    (hx : x ∈ localization₂ w.asIdeal (delAtr X.emb lam (DecoSet.tilH (ST := ST) hN pi d).1.Lsh)) {y : VV X.K sg}
    (hy : y ∈ nabAt X.emb sg d.1.N) : w.valuation X.K (pairBK sg (Br.brAt hN lam sg t x) y) ≤ 1 := by sorry
