-- Prove2me | Theorems.hex_ec.hex_ea.Thm_P2M_Formalism_MainNotions_BridgeLemma__mul_mem_flag_stabilizer_a657e9161d87
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mul_mem_flag_stabilizer_a657e9161d87
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:00:03.504151+00:00
-- url     : https://prove2.me/theorems/ecea7842-66b2-5771-91d3-66b9501bf61c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mul mem flag stabilizer a657e9161d87: P2 M Formalism Main Notions Bridge Lemma  mul mem flag stabilizer a657e9161d87
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mul mem flag stabilizer a657e9161d87 construction uses the P2 M Formalism Main Notions Bridge Lemma  mul mem flag stabilizer a657e9161d87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LiftsConjugateUnderStabilizer.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LiftsConjugateUnderStabilizer.lean#L74-L81

import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__mul_mem_flag_stabilizer_a657e9161d87 {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) {a b : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (ha : a ∈ stabF D F0) (hb : b ∈ stabF D F0) : a * b ∈ stabF D F0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mul_mem_flag_stabilizer» := P2M_Formalism_MainNotions_BridgeLemma__mul_mem_flag_stabilizer_a657e9161d87
