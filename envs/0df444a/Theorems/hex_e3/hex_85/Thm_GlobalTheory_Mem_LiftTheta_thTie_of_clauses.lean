-- Prove2me | Theorems.hex_e3.hex_85.Thm_GlobalTheory_Mem_LiftTheta_thTie_of_clauses
-- name    : GlobalTheory.Mem.LiftTheta.thTie_of_clauses
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:48:44.943722+00:00
-- url     : https://prove2.me/theorems/e3850e6c-b3c9-532a-a1a8-ee52dee17211
-- title:
--   Lift Theta: th Tie of clauses
-- statement:
--   The Lift Theta construction uses the th Tie of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftMatrixComputesLiftRational.lean#L186-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftMatrixComputesLiftRational.lean#L186-L225

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.Mem.LiftTheta.thTie_of_clauses {s : ℕ} (hOk : A.fam.Ok s) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb)
    (S0 : IndefData (A.side P ψ Zs)) (tup : T → D.what₂.Tup)
    (eMt : ∀ (i : Fin D.R.m) (t : T), (Fin (lDim D A P ψ i t) → D.what₂.LL) ≃ₗ[D.what₂.LL] D.what₂.MtL (tup t) ((i : ℕ) + 1))
    (hM : MtTie D A P ψ Zs tup eMt) {H : Fin D.R.m → Type} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (e : ∀ i : Fin D.R.m, D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] H i) (he : ∀ i, Function.Injective (e i))
    (w : ∀ i : Fin D.R.m, (Fin (S0.dW i) → D.what₂.LL) →ₛₗ[D.what₂.embLL] H i)
    (hli : ∀ i, LinearIndependent ℂ fun k => w i (Pi.single k 1))
    (hsp : ∀ i, Submodule.span ℂ (Set.range fun k => w i (Pi.single k 1)) = LinearMap.range (e i))
    (S : ∀ i, Set (H i)) (hS : ∀ i y, y ∈ S i ↔ ∃ x ∈ S0.M i, w i x = y)
    (hlat : ∀ i, intSpan D (e i '' (D.what₂.MjLat ((i : ℕ) + 1)).carrier) = intSpan D (S i))
    (hth : ∀ i t z, w i (S0.θ i t *ᵥ z) = e i (D.what₂.thetaP (tup t) ((i : ℕ) + 1)
      (D.what₂.jMt (tup t) ((i : ℕ) + 1) (eMt i t (lZ0 D A P ψ Zs i t *ᵥ z)))))
    (hsur : ∀ i t, Function.Surjective (S0.θ i t).mulVec) :
    ∃ jW, ThTie D A S0 tup eMt jW ∧ ∀ i y, e i (jW i y) = w i y := by sorry
