-- Prove2me | Theorems.hex_e1.hex_36.Thm_P2M_GlobalTheory_LevelForms_mem_eigenspace_iff__a5447a37daa1
-- name    : P2M_GlobalTheory_LevelForms_mem_eigenspace_iff__a5447a37daa1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:17.731272+00:00
-- url     : https://prove2.me/theorems/e136fff5-6659-584d-ba41-4940eb3c6c28
-- title:
--   P2 M Global Theory Level Forms mem eigenspace iff  a5447a37daa1: P2 M Global Theory Level Forms mem eigenspace iff  a5447a37daa1
-- statement:
--   The P2 M Global Theory Level Forms mem eigenspace iff  a5447a37daa1 construction uses the P2 M Global Theory Level Forms mem eigenspace iff  a5447a37daa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L67-L72

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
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
omit [Fintype G]

theorem P2M_GlobalTheory_LevelForms_mem_eigenspace_iff__a5447a37daa1 (P : Subgroup G) (lam : P →* LLˣ) (x : WL) :
    x ∈ A.typeP P lam ↔ ∀ p : P, twRep A p x = ((lam p : LLˣ) : LL) • x := by sorry

alias «GlobalTheory».«LevelForms».«mem_eigenspace_iff₂» := P2M_GlobalTheory_LevelForms_mem_eigenspace_iff__a5447a37daa1
