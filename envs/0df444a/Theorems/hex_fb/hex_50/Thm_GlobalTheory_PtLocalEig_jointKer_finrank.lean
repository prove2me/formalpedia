-- Prove2me | Theorems.hex_fb.hex_50.Thm_GlobalTheory_PtLocalEig_jointKer_finrank
-- name    : GlobalTheory.PtLocalEig.jointKer_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:02:33.333637+00:00
-- url     : https://prove2.me/theorems/fb507a3a-5ea5-503f-8493-2cfa75eabc99
-- title:
--   Pt Local Eig: joint Ker finrank
-- statement:
--   The Pt Local Eig construction uses the joint Ker finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankJointEigenspaceCoefficientFieldComplex.lean#L51-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankJointEigenspaceCoefficientFieldComplex.lean#L51-L86

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_47.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankJointEigenspaceCoefficientFieldComplex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PtLocalEig

theorem GlobalTheory.PtLocalEig.jointKer_finrank {K C : Type} [Field K] [Field C] (φ : K →+* C) {ι : Type} [Fintype ι] {G : Type}
    (Mg : G → Matrix ι ι K) :
    Module.finrank K ↥(⨅ g, LinearMap.ker (Matrix.mulVecLin (Mg g))) =
      Module.finrank C ↥(⨅ g, LinearMap.ker (Matrix.mulVecLin ((Mg g).map φ))) := by sorry
