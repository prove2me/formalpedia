-- Prove2me | Theorems.hex_e0.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_coeffs_zero_8259b1a79103
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_coeffs_zero_8259b1a79103
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:59.032456+00:00
-- url     : https://prove2.me/theorems/e0ccdd09-46b5-5374-9c66-6783980caf3d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr coeffs zero 8259b1a79103: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr coeffs zero 8259b1a79103
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr coeffs zero 8259b1a79103 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact contr coeffs zero 8259b1a79103 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L181-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L181-L190

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_coeffs_zero_8259b1a79103 {n : ℕ} (φ : KosC S ι V R 0 n) (I : KH.Cell K ι n)
    (w : Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) : contr w (coeffs φ I) = fun _ => 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«contr_coeffs_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_coeffs_zero_8259b1a79103
