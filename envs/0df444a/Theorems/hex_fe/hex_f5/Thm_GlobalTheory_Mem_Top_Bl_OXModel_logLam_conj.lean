-- Prove2me | Theorems.hex_fe.hex_f5.Thm_GlobalTheory_Mem_Top_Bl_OXModel_logLam_conj
-- name    : GlobalTheory.Mem.Top.Bl.OXModel.logLam_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:19.206331+00:00
-- url     : https://prove2.me/theorems/fef5f174-0fdb-5b4c-9454-e21220678891
-- title:
--   OXModel: log Lam conj
-- statement:
--   The OXModel construction uses the log Lam conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean#L109-L114

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0}

theorem GlobalTheory.Mem.Top.Bl.OXModel.logLam_conj {Z : R3.ReadL R F X0 Y} {X : DivX D} (hX : LamAre Z X) (h : R3.Lam3 Z)
    (hi : ∀ i : Fin D.R.m, iSupIndep (D.what₂.isot ((i : ℕ) + 1))) (hv : InfinitePlace.mk D.what₂.embLL = A3.A.v0)
    (i : Fin D.R.m) (σ) (h0 : D.what₂.isot ((i : ℕ) + 1) σ ≠ ⊥) (e) :
    X.logLam ((i : ℕ) + 1) σ (ComplexEmbedding.conjugate e) = X.logLam ((i : ℕ) + 1) σ e := by sorry
