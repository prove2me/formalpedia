-- Prove2me | Theorems.hex_fe.hex_c6.Thm_Formalism_IndefR_Links_RealDat3_weak_characterisation_with_error
-- name    : Formalism.IndefR.Links.RealDat3.weak_characterisation_with_error
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:28.660667+00:00
-- url     : https://prove2.me/theorems/fec625de-376f-5e26-8e34-f1c506067c7b
-- title:
--   Real Dat3: weak characterisation with error
-- statement:
--   The Real Dat3 construction uses the weak characterisation with error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeakCharacterisationWithError.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeakCharacterisationWithError.lean#L41-L43

import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Formalism.IndefR.Links.RealDat3
variable {R : RealDat3 D A3 Ks} {F : Face3 D A3}
set_option maxHeartbeats 1000000

theorem Formalism.IndefR.Links.RealDat3.weak_characterisation_with_error (h : R.WeakCharacterisation F) (e) : (R.withErr e).WeakCharacterisation F := by sorry
