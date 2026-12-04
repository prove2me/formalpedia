-- Prove2me | Theorems.hex_e4.hex_c6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ResidueInjectivityChar_ResInjAt_ext
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar.ResInjAt.ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:35:22.807285+00:00
-- url     : https://prove2.me/theorems/e4c654f8-de69-5c85-bc62-8e3cae4305d9
-- title:
--   Res Inj At: ext
-- statement:
--   The Res Inj At construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ResidueInjectivityChar.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ResidueInjectivityChar.lean#L37-L41

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar.ResInjAt.ext {R : RealDat D A Ks} (h : ResInjAt R) (i : Fin D.R.m) {U U' : MMap (R.MW i (sg0 D A))}
    (hU : U ∈ R.Wall i (sg0 D A)) (hU' : U' ∈ R.Wall i (sg0 D A))
    (e : ∀ v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ, U (fun ρ => v ρ) = U' (fun ρ => v ρ)) : U = U' := by sorry
