-- Prove2me | Theorems.hex_fd.hex_98.Thm_GlobalTheory_LatValUnr_ne_d_of_c_eq_zero
-- name    : GlobalTheory.LatValUnr.ne_d_of_c_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:36:27.644694+00:00
-- url     : https://prove2.me/theorems/fd984cd6-cbab-57f0-ac5d-91993a737169
-- title:
--   Lat Val Unr: ne d of c eq zero
-- statement:
--   The Lat Val Unr construction uses the ne d of c eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralit.lean#L121-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralit.lean#L121-L139

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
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
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (c_vp delta_vp IsFieldData)

theorem GlobalTheory.LatValUnr.ne_d_of_c_eq_zero {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {d : ℕ} {φ : I → E →+* ℂ}
    (hF : IsFieldData d φ) {𝔣 : Ideal (OF E)} (h𝔣 : IsBaseCond 𝔣) {l : ℕ} (hc : c_vp 𝔣 l = 0) : l ≠ d := by sorry
