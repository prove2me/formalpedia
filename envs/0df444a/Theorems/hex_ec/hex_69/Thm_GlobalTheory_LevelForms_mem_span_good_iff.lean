-- Prove2me | Theorems.hex_ec.hex_69.Thm_GlobalTheory_LevelForms_mem_span_good_iff
-- name    : GlobalTheory.LevelForms.mem_span_good_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:24.430957+00:00
-- url     : https://prove2.me/theorems/ec69e3fb-ebc2-5b22-8f89-1a8be783870d
-- title:
--   Level Forms: mem span good iff
-- statement:
--   The Level Forms construction uses the mem span good iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L92-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L92-L162

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.LevelForms.mem_span_good_iff (σ : LL →+* ℂ) {M : Type} [AddCommGroup M] [Module ℂ M] (e : W σ →ₗ[ℂ] M)
    (he : Function.Injective e) (a : G → M →ₗ[ℂ] M) (hspan : Submodule.span ℂ (Set.range (A.j σ)) = ⊤)
    (heq : ∀ g x, e (A.j σ (A.ρ g x)) = σ ((A.chi g : LLˣ) : LL) • a g (e (A.j σ x)))
    (c : G → LL) (h1 : A.eOp c ∘ₗ A.eOp c = A.eOp c) (h2 : ∀ g, A.eOp c ∘ₗ A.ρ g = A.ρ g ∘ₗ A.eOp c)
    (P : Subgroup G) (lam : P →* LLˣ) (h : W σ) :
    h ∈ Submodule.span ℂ (A.j σ '' (A.Wgood P lam c : Set WL)) ↔
      (∀ p : P, a p (e h) = σ ((lam p : LLˣ) : LL) • e h) ∧ ∑ g, σ (c g) • a g (e h) = e h := by sorry
