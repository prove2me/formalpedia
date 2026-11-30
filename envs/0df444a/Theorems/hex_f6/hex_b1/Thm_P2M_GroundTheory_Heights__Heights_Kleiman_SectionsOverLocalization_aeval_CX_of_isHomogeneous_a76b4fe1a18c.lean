-- Prove2me | Theorems.hex_f6.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_CX_of_isHomogeneous_a76b4fe1a18c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_CX_of_isHomogeneous_a76b4fe1a18c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:18.748968+00:00
-- url     : https://prove2.me/theorems/f6b16730-bc7a-592b-9763-8fea1768f3ca
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval CX of is Homogeneous a76b4fe1a18c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval CX of is Ho
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval CX of is Homogeneous a76b4fe1a18c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval CX of is Homogeneous a76b4fe1a18c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FiniteTwistsDegreeFormOfFirst.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FiniteTwistsDegreeFormOfFirst.lean#L19-L31

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_6c.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteTwistsDegreeFormOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_CX_of_isHomogeneous_a76b4fe1a18c {r : ℕ} (η : Fin r → Ω) {f : MvPolynomial (Fin r) S} {e : ℕ}
    (hf : f.IsHomogeneous e) :
    aeval (fun j => Polynomial.C (η j) * Polynomial.X) f = Polynomial.C (aeval η f) * Polynomial.X ^ e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_CX_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_CX_of_isHomogeneous_a76b4fe1a18c
