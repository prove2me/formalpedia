-- Prove2me | Theorems.hex_f1.hex_fd.Thm_GlobalTheory_CompactDualUnique_eq_cd
-- name    : GlobalTheory.CompactDualUnique.eq_cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:17:30.253774+00:00
-- url     : https://prove2.me/theorems/f1fd62b0-38e7-59ca-9e81-40196893003d
-- title:
--   Compact Dual Unique: eq cd
-- statement:
--   The Compact Dual Unique construction uses the eq cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HaarUpqEqOfOmegaDensity.lean#L76-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HaarUpqEqOfOmegaDensity.lean#L76-L98

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompactDualUnique

theorem GlobalTheory.CompactDualUnique.eq_cd (cd : CDHaar) (P Q : ℕ) (ν : Measure (UpqT P Q)) (νc : Measure (UpqT (P + Q) 0))
    (c : ENNReal) (hν : ν.IsHaarMeasure) (hνc : νc.IsHaarMeasure) (hp : IsProbabilityMeasure νc)
    (_h0 : c ≠ 0) (_ht : c ≠ ⊤) (h1 : OmegaDensity ν c) (h2 : OmegaDensity νc c) :
    ν = cd.cd P Q := by sorry
