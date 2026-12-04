-- Prove2me | Theorems.hex_ef.hex_bd.Thm_GlobalTheory_HeckeParts_inner_hecke
-- name    : GlobalTheory.HeckeParts.inner_hecke
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:36:44.836051+00:00
-- url     : https://prove2.me/theorems/efbdce5f-bac9-5636-8c8b-cbbabcd2298e
-- title:
--   Hecke Parts: inner hecke
-- statement:
--   The Hecke Parts construction uses the inner hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffHeckePolyOfComplex.lean#L295-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffHeckePolyOfComplex.lean#L295-L326

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Bridge Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeParts
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {L : LevDat D.host.E ℂ V.rank} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
  {S : D.what₂.Tau → SPar} {M : DSModel V S}
variable {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} {HM : HMod (MMap M)} {U : Submodule ℂ (MMap M)} {c : ℂ}

theorem GlobalTheory.HeckeParts.inner_hecke (hχ : ∀ k ∈ levG V β L, levChi V β L k = 1) (hμ : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ) (h : HM.Is U fun T T' => c * ipM M μ 𝓕 T T')
    (hU : U ≤ Mult θ M (levS V β L) (levChi V β L)) {x : GA D V} {A A' : Finset (GA D V)} (hA : IsDC (levG V β L) x A)
    (hA' : IsDC (levG V β L) x⁻¹ A') (hc : A.card = A'.card) {t t' : Module.End ℂ HM.H}
    (ht : ∀ y, HM.e (t y) = heckeOn M A (HM.e y)) (ht' : ∀ y, HM.e (t' y) = heckeOn M A' (HM.e y)) (y y' : HM.H) :
    ⟪t y, y'⟫_ℂ = ⟪y, t' y'⟫_ℂ := by sorry
