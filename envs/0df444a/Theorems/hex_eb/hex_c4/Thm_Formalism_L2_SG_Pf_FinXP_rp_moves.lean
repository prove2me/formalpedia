-- Prove2me | Theorems.hex_eb.hex_c4.Thm_Formalism_L2_SG_Pf_FinXP_rp_moves
-- name    : Formalism.L2.SG.Pf.FinXP.rp_moves
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:27.300431+00:00
-- url     : https://prove2.me/theorems/ebc42f6a-ca83-5132-ae51-3939c4565e72
-- title:
--   Fin XP: rp moves
-- statement:
--   The Fin XP construction uses the rp moves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L422-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L422-L441

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
open Formalism.L2.SG.TermTieOf

theorem Formalism.L2.SG.Pf.FinXP.rp_moves (q : RP Y u u') :
    ∃ n₁ n₂ m₁ m₂ : (VS D).V ≃ₗ[D.host.E] (VS D).V,
      n₁ ∈ NLam q.l1.lam (lf D (X.Fu u)) ∧ n₂ ∈ NLam q.l1.lam (lf D (X.Fu u)) ∧
      m₁ ∈ NLam q.l1.lam q.l1.frame ∧ m₂ ∈ NLam q.l1.lam q.l2.frame ∧
      (∀ a, frame (repF q.1.1) a = n₁ (m₁ (frame q.l1.frame a))) ∧ (repF q.1.1).zt = n₁ (m₁ q.l1.frame.zt) ∧
      (∀ a, frame (repF q.1.2) a = n₂ (m₂ (frame q.l2.frame a))) ∧ (repF q.1.2).zt = n₂ (m₂ q.l2.frame.zt) ∧
      Bof q = n₂ * m₂ * (q.l2.lin * q.l1.lin⁻¹) * 1 * m₁⁻¹ * n₁⁻¹ ∧
      q.1.1.lam = q.l1.lam ∧ q.l1.lam = q.l2.lam ∧ q.l1.lam' = q.l2.lam' ∧
      rowOf Y.TR (Y.cs u) (Y.cs u') q.l1 = rowOf Y.TR (Y.cs u) (Y.cs u') q.l2 := by sorry
