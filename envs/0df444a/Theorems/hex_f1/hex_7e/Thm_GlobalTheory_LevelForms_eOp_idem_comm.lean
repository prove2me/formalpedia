-- Prove2me | Theorems.hex_f1.hex_7e.Thm_GlobalTheory_LevelForms_eOp_idem_comm
-- name    : GlobalTheory.LevelForms.eOp_idem_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:06:39.746169+00:00
-- url     : https://prove2.me/theorems/f17eae9b-efa8-57d7-91ff-6ca65f89aa41
-- title:
--   Level Forms: e Op idem comm
-- statement:
--   The Level Forms construction uses the e Op idem comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L54-L64

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Arith
open GlobalTheory GlobalTheory.LevelForms
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL]
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {G : Type} [Group G] [Fintype G] (A : FormsL LL Ks WL W G)

theorem GlobalTheory.LevelForms.eOp_idem_comm (e : MonoidAlgebra LL G) (h1 : e * e = e) (h2 : ∀ b, b * e = e * b) :
    A.eOp (fun g => e.coeff g) ∘ₗ A.eOp (fun g => e.coeff g) = A.eOp (fun g => e.coeff g) ∧
      ∀ g, A.eOp (fun g => e.coeff g) ∘ₗ A.ρ g = A.ρ g ∘ₗ A.eOp (fun g => e.coeff g) := by sorry
