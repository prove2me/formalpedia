-- Prove2me | Theorems.hex_f4.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_quotH_zero_subsingleton_of_irrelevant_ca8b33cb30f6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_quotH_zero_subsingleton_of_irrelevant_ca8b33cb30f6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:57.195394+00:00
-- url     : https://prove2.me/theorems/f45bdd96-a015-5a3c-9205-b971d903ddcc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman quot H zero subsingleton of irrelevant ca8b33cb30f6: P2 M Ground Theory Heights  Heights Kleiman quot H zero subsingleton of irrelevant ca8b33cb30f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman quot H zero subsingleton of irrelevant ca8b33cb30f6 construction uses the P2 M Ground Theory Heights  Heights Kleiman quot H zero subsingleton of irrelevant ca8b33cb30f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltFinite.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltFinite.lean#L22-L45

import Mathlib
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_30.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechH0SectionsHypothesesLine
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_f6.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationRestrict
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_7b.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_quotH_zero_subsingleton_of_irrelevant_ca8b33cb30f6 (F : SubSystem S x Ω) (pp : Ideal (Poly S N))
    (hpp : ∀ i, (X i : Poly S N) ∈ pp) :
    Subsingleton (SubSystem.quotH F (F.twist (idealSys x pp)) 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«quotH_zero_subsingleton_of_irrelevant» := P2M_GroundTheory_Heights__Heights_Kleiman_quotH_zero_subsingleton_of_irrelevant_ca8b33cb30f6
