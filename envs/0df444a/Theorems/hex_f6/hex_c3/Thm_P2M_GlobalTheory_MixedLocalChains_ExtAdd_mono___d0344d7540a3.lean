-- Prove2me | Theorems.hex_f6.hex_c3.Thm_P2M_GlobalTheory_MixedLocalChains_ExtAdd_mono___d0344d7540a3
-- name    : P2M_GlobalTheory_MixedLocalChains_ExtAdd_mono___d0344d7540a3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:50:22.982674+00:00
-- url     : https://prove2.me/theorems/f6c37a67-a057-5cc6-932d-7c3ed25c51b8
-- title:
--   P2 M Global Theory Mixed Local Chains Ext Add mono   d0344d7540a3: P2 M Global Theory Mixed Local Chains Ext Add mono   d0344d7540a3
-- statement:
--   The P2 M Global Theory Mixed Local Chains Ext Add mono   d0344d7540a3 construction uses the P2 M Global Theory Mixed Local Chains Ext Add mono   d0344d7540a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkAdditiveExtension.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkAdditiveExtension.lean#L49-L71

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAddStatement
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveCompositionStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtension
import Theorems.hex_a2.hex_b5.Thm_P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.ExtAdd

theorem P2M_GlobalTheory_MixedLocalChains_ExtAdd_mono___d0344d7540a3 {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} (P : Pres B) :
    Mono P.ψ := by sorry

alias «GlobalTheory».«MixedLocalChains».«ExtAdd».«mono_ψ» := P2M_GlobalTheory_MixedLocalChains_ExtAdd_mono___d0344d7540a3
