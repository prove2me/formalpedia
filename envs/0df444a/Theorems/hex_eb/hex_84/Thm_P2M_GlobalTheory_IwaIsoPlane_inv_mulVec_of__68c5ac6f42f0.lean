-- Prove2me | Theorems.hex_eb.hex_84.Thm_P2M_GlobalTheory_IwaIsoPlane_inv_mulVec_of__68c5ac6f42f0
-- name    : P2M_GlobalTheory_IwaIsoPlane_inv_mulVec_of__68c5ac6f42f0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:07:24.312224+00:00
-- url     : https://prove2.me/theorems/eb843f6d-c581-5d4f-9257-0b6f113ad4c4
-- title:
--   P2 M Global Theory Iwa Iso Plane inv mul Vec of  68c5ac6f42f0: P2 M Global Theory Iwa Iso Plane inv mul Vec of  68c5ac6f42f0
-- statement:
--   The P2 M Global Theory Iwa Iso Plane inv mul Vec of  68c5ac6f42f0 construction uses the P2 M Global Theory Iwa Iso Plane inv mul Vec of  68c5ac6f42f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BruhatUnipotentLeviDecomp.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BruhatUnipotentLeviDecomp.lean#L100-L104

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
import Definitions.hex_77.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFormStatement
import Definitions.hex_23.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompIsotropicVector
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
import Definitions.hex_6a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatUnipotentLeviDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwaIsoPlane
open Matrix GlobalTheory.LeviIdeleHom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_IwaIsoPlane_inv_mulVec_of__68c5ac6f42f0 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) (c : AE F E) (hc : IsUnit c)
    (v w : Fin n → AE F E) (h : mat a *ᵥ v = c • w) : mat a⁻¹ *ᵥ w = hc.unit⁻¹.1 • v := by sorry

alias «GlobalTheory».«IwaIsoPlane».«inv_mulVec_of'» := P2M_GlobalTheory_IwaIsoPlane_inv_mulVec_of__68c5ac6f42f0
