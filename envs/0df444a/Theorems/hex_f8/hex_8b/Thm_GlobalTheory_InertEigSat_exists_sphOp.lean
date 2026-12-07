-- Prove2me | Theorems.hex_f8.hex_8b.Thm_GlobalTheory_InertEigSat_exists_sphOp
-- name    : GlobalTheory.InertEigSat.exists_sphOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:35.485198+00:00
-- url     : https://prove2.me/theorems/f88b1953-bfdd-51d8-a316-1547fd6a2eed
-- title:
--   Inert Eig Sat: exists sph Op
-- statement:
--   The Inert Eig Sat construction uses the exists sph Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValMulVecLe.lean#L351-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValMulVecLe.lean#L351-L397

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_7f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInertLocalDatumAtInertPlace
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Definitions.hex_ff.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonal
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompact
import Definitions.hex_41.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEq
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutside
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeEqZpowStdInertCompletionStatement
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValMulVecLe
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertEigSat
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult GlobalTheory.AdelicU GlobalTheory.LFun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
open Classical

theorem GlobalTheory.InertEigSat.exists_sphOp {n : ℕ} (hn : V.rank = n) {hF : D.host.F = maximalRealSubfield D.host.E} {PV : principalLevelFrame.RowPsi V n}
    (hs : GlobalTheory.NJoin.StdFrame hF PV) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : Formalism.UG.IsInertAt D.host.F D.host.E (w.under (𝓞 D.host.F)) w)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))} (Dv : InertDatum D.host.E n v w)
    (hc : IsConjAt D.sp.cm.sig (rfl : w.under (𝓞 D.host.F) = _) Dv.σw)
    (he : ∀ z, Dv.e (ReciprocityTheory.Aut.compAt D.host.E v (Formalism.IndefR.principalLevelFrame.tensCastR hF z)) = GlobalTheory.LFun.compAt D.host.F w z)
    (ht : ∀ κ : GAf D.host.E n,
      TrivOutside {v} κ ↔ PV.ψ κ ∈ (emb D.sp.cm.sig V.gram (w.under (𝓞 D.host.F))).range)
    {d : Fin n → ℤ} (hd : Antitone d) (t : Formalism.UG.GU Dv.σw n) (htd : t.1.1 = Matrix.diagonal fun k => Dv.ϖ ^ d k) :
    ∃ R : Finset (GAf D.host.E n), GlobalTheory.Hk3.SphOp V w (List.ofFn d) (R.image PV.ψ) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (φ : GAf D.host.E n → W),
        (∀ κ ∈ Umax D.host.E n, TrivOutside {v} κ → NG.rt D.host.E n κ φ = φ) →
        ∑ γ ∈ R, NG.rt D.host.E n γ φ =
          heckeFunI D.host.E n (Umax D.host.E n) Dv (Formalism.UG.dosetInd ℂ (Formalism.UG.KU Dv.σw n) t) φ := by sorry
