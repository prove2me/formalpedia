-- Prove2me | Theorems.hex_e3.hex_7a.Thm_GlobalTheory_InertInvar_hval_mul_KU
-- name    : GlobalTheory.InertInvar.hval_mul_KU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:10:01.892047+00:00
-- url     : https://prove2.me/theorems/e37a5c26-6c97-552e-8071-0daab7111c4e
-- title:
--   Inert Invar: hval mul KU
-- statement:
--   The Inert Invar construction uses the hval mul KU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertHeckeOperatorPreservesLevelInvariants.lean#L122-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertHeckeOperatorPreservesLevelInvariants.lean#L122-L141

import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_c7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorPreservesLevelInvariants
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.InertInvar
open scoped TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}

theorem GlobalTheory.InertInvar.hval_mul_KU (Dv : InertDatum L n v w) (h : Formalism.UG.GU Dv.σw n → ℂ)
    (hbi : IsBiInv (Formalism.UG.KU Dv.σw n) h) (k₁ k₂ : Formalism.UG.GU Dv.σw n)
    (hk₁ : k₁ ∈ Formalism.UG.KU Dv.σw n) (hk₂ : k₂ ∈ Formalism.UG.KU Dv.σw n) (m : GL (Fin n) (w.adicCompletion L)) :
    Dv.hval h ((k₁ : GL (Fin n) (w.adicCompletion L)) * m * k₂) = Dv.hval h m := by sorry
