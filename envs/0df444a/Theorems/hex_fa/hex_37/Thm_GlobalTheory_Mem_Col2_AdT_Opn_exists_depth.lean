-- Prove2me | Theorems.hex_fa.hex_37.Thm_GlobalTheory_Mem_Col2_AdT_Opn_exists_depth
-- name    : GlobalTheory.Mem.Col2.AdT.Opn.exists_depth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:49:22.862476+00:00
-- url     : https://prove2.me/theorems/fa3727fd-f199-5526-948d-3c9947ec9c8e
-- title:
--   Opn: exists depth
-- statement:
--   The Opn construction uses the exists depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepLevelContainsDeepCongruenceAtBadPrime.lean#L178-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepLevelContainsDeepCongruenceAtBadPrime.lean#L178-L236

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.Opn
open scoped TensorProduct
open Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra rlt_top rlt_isModTop rlt_topRing
variable [StarRing E]

theorem GlobalTheory.Mem.Col2.AdT.Opn.exists_depth (hc : CMData F E) {n : ℕ} (U : Subgroup (GL (Fin n) 𝒜))
    (hU : IsOpen {x : UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) 𝔸 | (x : GL (Fin n) 𝒜) ∈ U})
    (P : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) (hv : IsOver v P) :
    ∃ N : ℕ, ∀ z ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) 𝔸, (∀ v', v' ≠ v → bc (prV (E := E) v') z = 1) →
      GlobalTheory.TwU.CongAt P N z → z ∈ U := by sorry
