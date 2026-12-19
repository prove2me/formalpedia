-- Prove2me | Theorems.hex_fd.hex_c6.Thm_GlobalTheory_SlTwoCusp_continuous_of_isOpen_stab
-- name    : GlobalTheory.SlTwoCusp.continuous_of_isOpen_stab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:39:41.149203+00:00
-- url     : https://prove2.me/theorems/fdc6c089-80ec-5c9f-8ab5-adfd2fd79099
-- title:
--   Sl Two Cusp: continuous of is Open stab
-- statement:
--   The Sl Two Cusp construction uses the continuous of is Open stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousOfIsOpenStab.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousOfIsOpenStab.lean#L22-L43

import Definitions.hex_20.hex_06.Def_CompanionTheory_EightfoldTheory_VariationTheory_PublishedTheorems_ImportsAlt
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_d7.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousOfIsOpenStab
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.SlTwoCusp
open Topology

theorem GlobalTheory.SlTwoCusp.continuous_of_isOpen_stab : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (φ : TR.Sm F a),
    IsOpen {k | TR.finRep F a k φ = φ} → Continuous φ.1 := by sorry
