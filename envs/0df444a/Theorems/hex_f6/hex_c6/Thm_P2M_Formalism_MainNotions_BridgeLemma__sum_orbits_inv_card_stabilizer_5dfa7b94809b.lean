-- Prove2me | Theorems.hex_f6.hex_c6.Thm_P2M_Formalism_MainNotions_BridgeLemma__sum_orbits_inv_card_stabilizer_5dfa7b94809b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__sum_orbits_inv_card_stabilizer_5dfa7b94809b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:46.96938+00:00
-- url     : https://prove2.me/theorems/f6c65c87-f465-5777-94a9-5779c1510d03
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  sum orbits inv card stabilizer 5dfa7b94809b: P2 M Formalism Main Notions Bridge Lemma  sum orbits inv card stabilizer 5dfa7b94809b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  sum orbits inv card stabilizer 5dfa7b94809b construction uses the P2 M Formalism Main Notions Bridge Lemma  sum orbits inv card stabilizer 5dfa7b94809b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L16-L43

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MulAction

theorem P2M_Formalism_MainNotions_BridgeLemma__sum_orbits_inv_card_stabilizer_5dfa7b94809b (A G : Type) [Group A] [MulAction A G] [Finite A] [Finite G] :
    ∑ᶠ ω : Quotient (orbitRel A G), ((Nat.card (stabilizer A ω.out) : ℕ) : ℝ)⁻¹ =
      (Nat.card G : ℝ) / (Nat.card A : ℝ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«sum_orbits_inv_card_stabilizer» := P2M_Formalism_MainNotions_BridgeLemma__sum_orbits_inv_card_stabilizer_5dfa7b94809b
