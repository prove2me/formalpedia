-- Prove2me | Theorems.hex_f8.hex_0a.Thm_GlobalTheory_RowTest_Choice_FieldOK_fieldCond
-- name    : GlobalTheory.RowTest.Choice.FieldOK.fieldCond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:36:45.97187+00:00
-- url     : https://prove2.me/theorems/f80aa2bc-5bca-5750-ad85-e89448f5d8b9
-- title:
--   Field OK: field Cond
-- statement:
--   The Field OK construction uses the field Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MemHalfCosetSelf.lean#L347-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MemHalfCosetSelf.lean#L347-L407

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
  {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
open GlobalTheory.RowTest.Choice
variable (ch : Choice R)
variable {ch}

theorem GlobalTheory.RowTest.Choice.FieldOK.fieldCond (h : ch.FieldOK) (hW : ch.W.Over R) (G' : GlobalTheory.Grid.GridPre R)
    (h1 : ∀ i, 1 ≤ i → i ≤ D.R.m → G'.chiH i = ch.G.ch.chiH i ∧ G'.chi i = ch.G.ch.chi i)
    (h2 : G'.toPlaceDat.W R.Pg = ch.G.pl.W0) (h3 : ∀ w ∈ ch.G.pl.W0, G'.toPlaceDat.depth w = depthAt ch.G w)
    (hL : ∀ i j Λ₀, GlobalTheory.CMVal.IsHeckeL (SqNum.nuH ch.G A.μ0 i j) Λ₀ → ∀ s : ℕ, 1 ≤ s → Λ₀ s ≠ 0)
    (hB : ∀ i j, ∃ (B B' WW : HSp D) (X : Tri T B B' WW), IsBottomTri ch.W i j X)
    (hI : ∀ i j (B B' WW : HSp D) (X : Tri T B B' WW), IsBottomTri ch.W i j X → ∀ t,
      (∀ P g, IntegrableOn (X.ker ch.W.ψ ch.W.θ t P g) X.fd X.m) ∧ ∀ P g, IntegrableOn (X.ker' ch.W.ψ ch.W.θ t P g) X.fd' X.m') :
    FieldCond G' := by sorry
