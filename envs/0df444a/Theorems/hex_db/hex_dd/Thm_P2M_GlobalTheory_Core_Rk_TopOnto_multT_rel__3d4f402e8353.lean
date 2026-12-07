-- Prove2me | Theorems.hex_db.hex_dd.Thm_P2M_GlobalTheory_Core_Rk_TopOnto_multT_rel__3d4f402e8353
-- name    : P2M_GlobalTheory_Core_Rk_TopOnto_multT_rel__3d4f402e8353
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:46.735601+00:00
-- url     : https://prove2.me/theorems/dbdd3605-d2be-5dc3-b7bc-9a137ac71b4f
-- title:
--   P2 M Global Theory Core Rk Top Onto mult T rel  3d4f402e8353: P2 M Global Theory Core Rk Top Onto mult T rel  3d4f402e8353
-- statement:
--   The P2 M Global Theory Core Rk Top Onto mult T rel  3d4f402e8353 construction uses the P2 M Global Theory Core Rk Top Onto mult T rel  3d4f402e8353 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SurjectiveTopMap.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SurjectiveTopMap.lean#L78-L85

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_4f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMemMultT
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OnFrameOfSignature
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SurjectiveTopMap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TopOnto
open GlobalTheory.Mem.ColAd GlobalTheory.Core.Rk.TopLift GlobalTheory.Core.Rk.Top.Model GlobalTheory.PointAtPlaceHom Formalism.MainNotions.StandardLattice Matrix
variable {D : D7} {θ : InfFam D} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem P2M_GlobalTheory_Core_Rk_TopOnto_multT_rel__3d4f402e8353 {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ} (x x' : GA D V) (c : ℂ)
    (h : ∀ m, IsMultMap θ M J χ m → ∀ v, m v x' = c * m v x) {T} (hT : T ∈ MultT θ M J χ) (v : SmT M) :
    T v x' = c * T v x := by sorry

alias «GlobalTheory».«Core».«Rk».«TopOnto».«multT_rel'» := P2M_GlobalTheory_Core_Rk_TopOnto_multT_rel__3d4f402e8353
