-- Prove2me | Theorems.hex_dc.hex_b2.Thm_GlobalTheory_SeeSaw_GModel_exists_gLoc
-- name    : GlobalTheory.SeeSaw.GModel.exists_gLoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:24:21.7986+00:00
-- url     : https://prove2.me/theorems/dcb297a2-9605-51d3-8aa7-a2424c18c817
-- title:
--   GModel: exists g Loc
-- statement:
--   The GModel construction uses the exists g Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsFoldr.lean#L104-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsFoldr.lean#L104-L212

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDblClosed
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_7f.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsFoldr
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.GModel
variable {D : D7} {c : Comm D} {v : VCom c}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SeeSaw.GModel.exists_gLoc (v : VCom c) [MeasurableSpace k] [BorelSpace k] (ν : Measure k) (unitVol : IsUnitVol ν) (q : GlobalTheory.FinPl.SplitPt D k)
    (unit : q.UnitAA) (s : ℕ) (hs : s + 1 + 1 = D.R.m) (S : SymData k s D.R.k) (char : (ofSplit q).IsChar c.ψ S.ψ)
    (FX : ∀ j, j ≤ s + 1 → GlobalTheory.LocMod.Frame k (c.X j).rank (XIx (Fin D.R.k) (Fin D.R.t) j))
    (FT : GlobalTheory.LocMod.Frame k c.T.rank (Ix (Fin D.R.k ⊕ Fin (s + 1)) (Fin D.R.t) (s + 2)))
    (FM : GlobalTheory.LocMod.Frame k (c.X (s + 1 + 1)).rank (Ix (Fin D.R.k ⊕ Fin (s + 1)) (Fin D.R.t) (s + 2) ⊕ Unit))
    (a₀ : k) (hc : valuation k a₀ = 1) (hxi : valuation k (ofSplit q).xi = 1)
    (hz_unit : ∀ j ρ h, valuation k ((ofSplit q).hz (c.B j ρ h)) = 1) (z₀ : Fin c.Lz.rank → k)
    (last : FM.β = fromCols ((c.oT (s + 1 + 1) hs).iA.map (ofSplit q).pr * FT.β)
      (Matrix.of fun r _ => ((c.oT (s + 1 + 1) hs).iB.map (ofSplit q).pr *ᵥ z₀) r))
    (tau : ∀ h, (v.τ s h).map (ofSplit q).pr *ᵥ z₀ = (-((ofSplit q).xi * a₀)) • fun i => (ofSplit q).pr ((c.bes s 0 h).ζ i))
    (latX : ∀ j hj, IntIn q (c.X j) (FX j hj) (c.x j).L) (latM : IntIn q (c.X (s + 1 + 1)) FM (c.x (s + 1 + 1)).L)
    (hLat : ∀ (V : HSp D) (Y : Type) [Fintype Y] [DecidableEq Y] (F : GlobalTheory.LocMod.Frame k V.rank Y), ∃ L, IsSelfDualC V L ∧ IntIn q V F L)
    (hComb : ∀ (V W : HSp D) (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
      (F' : GlobalTheory.LocMod.Frame k V.rank Y') (F : GlobalTheory.LocMod.Frame k W.rank Y) (Φ : SB (Matrix Y Y' k)),
      ∃ e, (ofSplit q).IsCombAt c.ψ F' F e Φ.1) :
    ∃ N NT, (∀ j, j < D.R.m → IsSelfDualC (c.V j) (N j)) ∧ IsSelfDualC c.T NT ∧ Nonempty (GLoc { v with N := N, NT := NT }) := by sorry
