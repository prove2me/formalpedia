-- Prove2me | Theorems.hex_e7.hex_fa.Thm_P2M_Formalism_BasicNotions_Examples__rankRecord_host_1a8eee41a775
-- name    : P2M_Formalism_BasicNotions_Examples__rankRecord_host_1a8eee41a775
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:58:41.581094+00:00
-- url     : https://prove2.me/theorems/e7fa24bb-7116-5cb4-91c8-6ab2a0cab512
-- title:
--   P2 M Formalism Basic Notions Examples  rank Record host 1a8eee41a775: P2 M Formalism Basic Notions Examples  rank Record host 1a8eee41a775
-- statement:
--   The P2 M Formalism Basic Notions Examples  rank Record host 1a8eee41a775 construction uses the P2 M Formalism Basic Notions Examples  rank Record host 1a8eee41a775 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RankRecordRowDimensionZero.lean#L324-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RankRecordRowDimensionZero.lean#L324-L324

import Definitions.hex_aa.hex_12.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GenericMemberLevelNearLower
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
variable {R : Ranks}
variable (H : Host R)
variable (hc : Tau2 R → HCParam R) (Del : ℚ) (hDel : 0 < Del)
  (hgap : ∀ (τ : Tau2 R) (l : ℕ) (h : l + 1 < R.k - 1),
    (hc τ).v ⟨l, by omega⟩ - (hc τ).v ⟨l + 1, h⟩ = 4 * Del)
  (hlet : ∀ (τ : Tau2 R) (l : ℕ) (h : l < R.k - 2),
    (hc τ).u ⟨l + 1, by omega⟩ = (hc τ).v ⟨l, by omega⟩ - 1 / 2)
  (cdS : ∀ (n : ℕ) (_ : Fin n → Bool), NNReal) (hcdS : ∀ n ε, 0 < cdS n ε)
  (dsg : Tau2 R → ℝ) (hdsg : ∀ ρ, 0 < dsg ρ) (etaF : ℝ)
variable (T : ℕ) [hT : Fact T.Prime] (Ts : ℝ) (hTs : 0 < Ts) (Gam : ℝ) (hG : 1 < Gam)
  (hw1 : Ts ≤ T) (hw2 : (T : ℝ) ≤ (1 + 1 / ((R.f : ℝ) * R.k)) * Ts)
  (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) (ht : THyp H)
  (hlev : T ∈ H.levelPrimes) (hpde : T ≠ H.pde ∧ T ≠ H.pde')
  (pz : 𝓞 H.E) (hK : (pz : H.E) ∈ H.K) (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
  (hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)})
  (G : LocalGap H)

theorem P2M_Formalism_BasicNotions_Examples__rankRecord_host_1a8eee41a775 : (⟨(rankRecord H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G).R, (rankRecord H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G).host⟩ : Σ R : Ranks, Host R) = ⟨R, H⟩ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«rankRecord_host» := P2M_Formalism_BasicNotions_Examples__rankRecord_host_1a8eee41a775
